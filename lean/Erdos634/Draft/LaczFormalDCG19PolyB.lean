-- Draft/LaczFormalDCG19PolyB.lean -- NON-CONVEX WITNESS for `thm4_poly` (LaczFormalDCG19PolyA): the L-shaped hexagon
--   (0,0),(2,0),(2,1),(1,1),(1,2),(0,2) (reflex corner 3 pi/2 at (1,1)) dissected into THREE right isosceles triangles
--   TA=(0,0),(2,0),(0,2), TB=(2,1),(2,0),(1,1), TC=(1,2),(1,1),(0,2) (sizes 2,1,1).  The hypotenuse of TA runs THROUGH the reflex corner (1,1):
--   tile-corner sum there is pi/2 = 3 pi/2 - pi (the printed `a_i - 1` alternative).  Labelling by right-angle vertex = type 0 is irregular.
--   `CornerData` holds; `lshape_triples_nonempty`, `thm4_lshape`.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19PolyA

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.CertCoord Erdos634.CertGeom Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement
open Erdos634.Draft.FluxPaperWitness (cornerAngle_mem' dist_eq_of_sq)

namespace Erdos634.Draft.LaczFormal4

set_option maxHeartbeats 6400000

theorem mkPt_inj {a b c d : ℝ} : mkPt a b = mkPt c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have h0 := congrArg (fun p : Plane => p 0) h
    have h1 := congrArg (fun p : Plane => p 1) h
    simp at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem s2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

/-- Opposite side lengths of a right isosceles triangle with right angle at the first vertex (legs `s`). -/
theorem rtOpp (a b c d e f s : ℝ) (hs : 0 < s) (hdet : det3 a b c d e f ≠ 0)
    (h1 : (a - c) ^ 2 + (b - d) ^ 2 = s ^ 2) (h2 : (e - a) ^ 2 + (f - b) ^ 2 = s ^ 2)
    (h3 : (c - e) ^ 2 + (d - f) ^ 2 = (Real.sqrt 2 * s) ^ 2) :
    (mkTri a b c d e f hdet).oppLen 0 = Real.sqrt 2 * s ∧ (mkTri a b c d e f hdet).oppLen 1 = s ∧
      (mkTri a b c d e f hdet).oppLen 2 = s := by
  have hr : 0 ≤ Real.sqrt 2 * s := by positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold Tri.oppLen
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl]
    apply dist_eq_of_sq hr
    show dist (mkPt c d) (mkPt e f) ^ 2 = _
    rw [dist_sq_mkPt]; exact h3
  · unfold Tri.oppLen
    simp only [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl]
    apply dist_eq_of_sq hs.le
    show dist (mkPt e f) (mkPt a b) ^ 2 = _
    rw [dist_sq_mkPt]; exact h2
  · unfold Tri.oppLen
    simp only [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
    apply dist_eq_of_sq hs.le
    show dist (mkPt a b) (mkPt c d) ^ 2 = _
    rw [dist_sq_mkPt]; exact h1

noncomputable def T0 : Tri := mkTri 0 0 1 0 0 1 (by unfold det3; norm_num)
noncomputable def TA : Tri := mkTri 0 0 2 0 0 2 (by unfold det3; norm_num)
noncomputable def TB : Tri := mkTri 2 1 2 0 1 1 (by unfold det3; norm_num)
noncomputable def TC : Tri := mkTri 1 2 1 1 0 2 (by unfold det3; norm_num)

theorem T0_opp : T0.oppLen 0 = Real.sqrt 2 * 1 ∧ T0.oppLen 1 = 1 ∧ T0.oppLen 2 = 1 :=
  rtOpp 0 0 1 0 0 1 1 one_pos _ (by norm_num) (by norm_num) (by rw [mul_one, s2sq]; norm_num)
theorem TA_opp : TA.oppLen 0 = Real.sqrt 2 * 2 ∧ TA.oppLen 1 = 2 ∧ TA.oppLen 2 = 2 :=
  rtOpp 0 0 2 0 0 2 2 two_pos _ (by norm_num) (by norm_num) (by rw [mul_pow, s2sq]; norm_num)
theorem TB_opp : TB.oppLen 0 = Real.sqrt 2 * 1 ∧ TB.oppLen 1 = 1 ∧ TB.oppLen 2 = 1 :=
  rtOpp 2 1 2 0 1 1 1 one_pos _ (by norm_num) (by norm_num) (by rw [mul_one, s2sq]; norm_num)
theorem TC_opp : TC.oppLen 0 = Real.sqrt 2 * 1 ∧ TC.oppLen 1 = 1 ∧ TC.oppLen 2 = 1 :=
  rtOpp 1 2 1 1 0 2 1 one_pos _ (by norm_num) (by norm_num) (by rw [mul_one, s2sq]; norm_num)

theorem ang_scaled (U : Tri) (c : ℝ) (hc : 0 < c) (h0 : U.oppLen 0 = c * T0.oppLen 0) (h1 : U.oppLen 1 = c * T0.oppLen 1)
    (h2 : U.oppLen 2 = c * T0.oppLen 2) (j : Fin 3) : U.angleAt j = T0.angleAt j :=
  Erdos634.Draft.LaczFormal.angleAt_of_scaled T0 U c hc (fun j => by fin_cases j <;> assumption) j

theorem TA_ang (j : Fin 3) : TA.angleAt j = T0.angleAt j :=
  ang_scaled TA 2 two_pos (by rw [TA_opp.1, T0_opp.1]; ring) (by rw [TA_opp.2.1, T0_opp.2.1]; ring)
    (by rw [TA_opp.2.2, T0_opp.2.2]; ring) j
theorem TB_ang (j : Fin 3) : TB.angleAt j = T0.angleAt j :=
  ang_scaled TB 1 one_pos (by rw [TB_opp.1, T0_opp.1]; ring) (by rw [TB_opp.2.1, T0_opp.2.1]; ring)
    (by rw [TB_opp.2.2, T0_opp.2.2]; ring) j
theorem TC_ang (j : Fin 3) : TC.angleAt j = T0.angleAt j :=
  ang_scaled TC 1 one_pos (by rw [TC_opp.1, T0_opp.1]; ring) (by rw [TC_opp.2.1, T0_opp.2.1]; ring)
    (by rw [TC_opp.2.2, T0_opp.2.2]; ring) j

theorem T0_ang0 : T0.angleAt 0 = Real.pi / 2 := by
  have hpi := Real.pi_pos
  have key : Real.cos (T0.angleAt 0) = 0 := by
    rw [Erdos634.Draft.G3CAng.cos_angleAt_opp T0 0 (by rw [show (0 : Fin 3) + 1 = 1 from rfl, T0_opp.2.1]; norm_num)
      (by rw [show (0 : Fin 3) + 2 = 2 from rfl, T0_opp.2.2]; norm_num)]
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, T0_opp.1, T0_opp.2.1, T0_opp.2.2]
    rw [mul_one, s2sq]; norm_num
  exact Real.injOn_cos (cornerAngle_mem' _ _ _) ⟨by positivity, by linarith⟩ (key.trans Real.cos_pi_div_two.symm)

theorem T0_ang1 : T0.angleAt 1 = Real.pi / 4 := by
  have hpi := Real.pi_pos
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have key : Real.cos (T0.angleAt 1) = Real.cos (Real.pi / 4) := by
    rw [Erdos634.Draft.G3CAng.cos_angleAt_opp T0 1 (by rw [show (1 : Fin 3) + 1 = 2 from rfl, T0_opp.2.2]; norm_num)
      (by rw [show (1 : Fin 3) + 2 = 0 from rfl, T0_opp.1]; positivity)]
    simp only [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, T0_opp.1, T0_opp.2.1, T0_opp.2.2,
      Real.cos_pi_div_four]
    rw [mul_one]
    field_simp
    nlinarith [s2sq]
  exact Real.injOn_cos (cornerAngle_mem' _ _ _) ⟨by positivity, by linarith⟩ key

theorem T0_ang2 : T0.angleAt 2 = Real.pi / 4 := by
  have hpi := Real.pi_pos
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have key : Real.cos (T0.angleAt 2) = Real.cos (Real.pi / 4) := by
    rw [Erdos634.Draft.G3CAng.cos_angleAt_opp T0 2 (by rw [show (2 : Fin 3) + 1 = 0 from rfl, T0_opp.1]; positivity)
      (by rw [show (2 : Fin 3) + 2 = 1 from rfl, T0_opp.2.1]; norm_num)]
    simp only [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, T0_opp.1, T0_opp.2.1, T0_opp.2.2,
      Real.cos_pi_div_four]
    rw [mul_one]
    field_simp
    nlinarith [s2sq]
  exact Real.injOn_cos (cornerAngle_mem' _ _ _) ⟨by positivity, by linarith⟩ key

end Erdos634.Draft.LaczFormal4
