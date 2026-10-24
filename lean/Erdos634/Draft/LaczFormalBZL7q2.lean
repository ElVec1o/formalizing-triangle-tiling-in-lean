-- Draft/LaczFormalBZL7q2.lean -- Non-vacuity audit (part 3) of `caseO_impossible_unc` (LaczFormalBZL7p2): the block with `¬ Comm a c` REPLACED by `Comm a c`.
-- Tile (a,b,c) = (3,5,7): gamma = 2pi/3 opposite c, cos alpha = 13/14, so alpha/pi is irrational (Niven).  `tB` = the parallelogram with vertices
-- (0,0), (5,0), (5+13/2, 3 sqrt3/2), (13/2, 3 sqrt3/2) cut along the diagonal of length a = 3 (glued along a) into two point-reflected copies of the tile.
-- PROVED: alpha irrational, `TwoPiThreeData alpha 3 5 7`, `Comm 3 7`.  FAILS: `NoGammaCorner`: the glue-end U = (5,0) is a polygon vertex carrying the gamma corner of tile 0
-- (corner there = beta + gamma = pi - alpha).  Reason (not formalised in general): in a 2-tile parallelogram EVERY tile vertex is a polygon vertex, so some tile has gamma at a polygon vertex;
-- hence NO PolyTiling 2 4 satisfies `NoGammaCorner` for a tile with gamma = 2pi/3.  The Comm replacement is irrelevant to this failure.  So `tB` does NOT witness the block either.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012) Thm 2.1), Beeson-Zhang (arXiv 2604.01314).
import Erdos634.Draft.LaczFormalBZL7m1
import Erdos634.Draft.LaczFormalBZL7p2

set_option maxHeartbeats 800000

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.CertCoord
open Erdos634.Draft.LaczFormal.RG Erdos634.Draft.LaczFormal.CaseO

namespace Erdos634.Draft.LaczFormal.RG

noncomputable def tB : PolyTiling 2 4 := pTiling 5 (13 / 2) (3 * iT) (by norm_num) (by have := iT_pos; positivity)

private theorem nrm (a b r : ℝ) (hr : 0 ≤ r) (h : a ^ 2 + b ^ 2 = r ^ 2) : ‖mkPt a b‖ = r := by
  have h2 : ‖mkPt a b‖ ^ 2 = r ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [Fin.sum_univ_two, mkPt]
    linarith
  have := norm_nonneg (mkPt a b)
  nlinarith

private theorem sub_mk (a b c d : ℝ) : mkPt a b - mkPt c d = mkPt (a - c) (b - d) := by
  ext j; fin_cases j <;> simp [mkPt]

private theorem dst (a b c d r : ℝ) (hr : 0 ≤ r) (h : (a - c) ^ 2 + (b - d) ^ 2 = r ^ 2) : dist (mkPt a b) (mkPt c d) = r := by
  rw [dist_eq_norm, sub_mk]; exact nrm _ _ r hr h

theorem tB_opp2 : tB.C.model.oppLen 2 = 3 := by
  have hh := iT_sq
  show dist (mkPt 5 0) (mkPt (13 / 2) (3 * iT)) = 3
  exact dst _ _ _ _ _ (by norm_num) (by nlinarith)

theorem tB_opp1 : tB.C.model.oppLen 1 = 5 := by
  show dist (mkPt 0 0) (mkPt 5 0) = 5
  exact dst _ _ _ _ _ (by norm_num) (by norm_num)

theorem tB_opp0 : tB.C.model.oppLen 0 = 7 := by
  have hh := iT_sq
  show dist (mkPt (13 / 2) (3 * iT)) (mkPt 0 0) = 7
  exact dst _ _ _ _ _ (by norm_num) (by nlinarith)

theorem tB_cos_alpha : Real.cos (angleAt tB.C.model 2) = 13 / 14 := by
  have hh := iT_sq
  show Real.cos (EuclideanGeometry.angle (mkPt 5 0) (mkPt 0 0) (mkPt (13 / 2) (3 * iT))) = 13 / 14
  unfold EuclideanGeometry.angle
  simp only [vsub_eq_sub]
  have n1 : ‖mkPt 5 0 - mkPt 0 0‖ = 5 := by rw [sub_mk]; exact nrm _ _ 5 (by norm_num) (by norm_num)
  have n2 : ‖mkPt (13 / 2) (3 * iT) - mkPt 0 0‖ = 7 := by rw [sub_mk]; exact nrm _ _ 7 (by norm_num) (by nlinarith)
  have hin : inner ℝ (mkPt 5 0 - mkPt 0 0) (mkPt (13 / 2) (3 * iT) - mkPt 0 0) = 65 / 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mkPt]
    norm_num
  rw [InnerProductGeometry.cos_angle, hin, n1, n2]
  norm_num

theorem tB_gamma : angleAt tB.C.model 0 = 2 * Real.pi / 3 := by
  have hh := iT_sq
  show EuclideanGeometry.angle (mkPt (13 / 2) (3 * iT)) (mkPt 5 0) (mkPt 0 0) = 2 * Real.pi / 3
  unfold EuclideanGeometry.angle
  simp only [vsub_eq_sub]
  have n1 : ‖mkPt (13 / 2) (3 * iT) - mkPt 5 0‖ = 3 := by rw [sub_mk]; exact nrm _ _ 3 (by norm_num) (by nlinarith)
  have n2 : ‖mkPt 0 0 - mkPt 5 0‖ = 5 := by rw [sub_mk]; exact nrm _ _ 5 (by norm_num) (by norm_num)
  have hin : inner ℝ (mkPt (13 / 2) (3 * iT) - mkPt 5 0) (mkPt 0 0 - mkPt 5 0) = -15 / 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mkPt]
    norm_num
  unfold InnerProductGeometry.angle
  rw [hin, n1, n2]
  have : (-15 / 2 : ℝ) / (3 * 5) = Real.cos (2 * Real.pi / 3) := by
    have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  rw [this, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

theorem tB_alpha_irr : ¬ ∃ r : ℚ, angleAt tB.C.model 2 = (r : ℝ) * Real.pi := by
  rintro ⟨r, hr⟩
  have h2 := niven (θ := 2 * angleAt tB.C.model 2) ⟨2 * r, by rw [hr]; push_cast; ring⟩
    ⟨71 / 98, by rw [Real.cos_two_mul, tB_cos_alpha]; norm_num⟩
  rw [Real.cos_two_mul, tB_cos_alpha] at h2
  norm_num at h2

theorem tB_data : tB.C.model.TwoPiThreeData (angleAt tB.C.model 2) 3 5 7 := by
  have hs := Erdos634.Draft.LaczFormal.angleAt_sum tB.C.model
  have e0 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
  have e1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
  have e2 : (Equiv.swap (0 : Fin 3) 2) 2 = 0 := by decide
  refine ⟨Equiv.swap 0 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e0]; rfl
  · rw [e0]; exact tB_opp2
  · rw [e1]
    have g : tB.C.model.angleAt 0 = 2 * Real.pi / 3 := tB_gamma
    have h2 : angleAt tB.C.model 2 = tB.C.model.angleAt 2 := rfl
    linarith
  · rw [e1]; exact tB_opp1
  · rw [e2]; exact tB_gamma
  · rw [e2]; exact tB_opp0

theorem tB_comm : Comm (3 : ℝ) 7 := ⟨7, 3, by norm_num, by norm_num, by norm_num⟩

theorem tB_not_noGamma : ¬ NoGammaCorner tB.C tB.P := fun h =>
  h 1 0 0 rfl tB_gamma

/-- **`caseO_block_wit_commac`.**  For the glued-along-`a` parallelogram `tB` (tile (3,5,7), N = 2, M = 4): `alpha/pi` irrational, `TwoPiThreeData alpha 3 5 7`, `Comm 3 7` hold;
`NoGammaCorner` FAILS (gamma corner of tile 0 at the polygon vertex (5,0)).  So the block with `Comm a c` is NOT witnessed by `tB`; the obstruction is `NoGammaCorner`, not the Comm clause. -/
theorem caseO_block_wit_commac :
    (¬ ∃ r : ℚ, angleAt tB.C.model 2 = (r : ℝ) * Real.pi) ∧
    tB.C.model.TwoPiThreeData (angleAt tB.C.model 2) 3 5 7 ∧ Comm (3 : ℝ) 7 ∧ ¬ NoGammaCorner tB.C tB.P :=
  ⟨tB_alpha_irr, tB_data, tB_comm, tB_not_noGamma⟩

end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.caseO_block_wit_commac
