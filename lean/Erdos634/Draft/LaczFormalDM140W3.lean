-- Draft/LaczFormalDM140W3.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.1, residue tile (4,10,10)/24: a REAL witness for `T51i3.hkill_geo`.
--   The isosceles triangle `Tiso` = (0,0), (2,0), (1, 2 + sqrt 3) has angles (5 pi/12, 5 pi/12, pi/6) = (10,10,4) pi/24; the one-tile `SimRD` `oneTile Tiso` has region = carrier of `Tiso`.
--   Labels: a = 2 (pi/6), b = 0, l = 1; corner counts c = ![![1,0,0],![1,0,0],![0,0,1]].  Every hypothesis of `hkill_geo` is discharged (hres = `Resid 24 4 10 10`, 5th clause).
--   Only ONE piece: a multi-tile dissection by (4,10,10)/24 pieces of such a triangle is not constructed here (none is known to this file); the point is that no hypothesis of
--   `hkill_geo` is vacuous (the audit's open item: "hkill_geo has no Lean witness").
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.1), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140W1
import Erdos634.Draft.LaczFormalDM140T51i3
import Erdos634.Draft.LaczFormalDM140T53c

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.CertCoord Erdos634.Draft.LaczFormal.RG Erdos634.Draft.LaczFormal.T51j4
open Erdos634.Draft.LaczFormal.W1
open Erdos634.Laczkovich.L1990H (modelAngles)
open Erdos634.Laczkovich.L23W (cotFieldS)
open Erdos634.Draft.LaczFormal4 (T3)
open Erdos634.Draft.LaczFormal4.T51d (Resid)
open Erdos634.Draft.SumTwoSquares

namespace Erdos634.Draft.LaczFormal.W3

noncomputable def sq' : ℝ := Real.sqrt (8 + 4 * rt)

theorem sq'_sq : sq' ^ 2 = 8 + 4 * rt := Real.sq_sqrt (by have := rt_pos; linarith)
theorem sq'_pos : 0 < sq' := Real.sqrt_pos.mpr (by have := rt_pos; linarith)

theorem dI : Erdos634.CertCoord.det3 0 0 2 0 1 (2 + rt) ≠ 0 := by
  have := rt_pos; unfold Erdos634.CertCoord.det3; nlinarith

noncomputable def Tiso : Erdos634.Geometry.Tri := mkTri 0 0 2 0 1 (2 + rt) dI

theorem I0 : Tiso.oppLen 0 = sq' :=
  dsq _ _ _ _ _ sq'_pos.le (by rw [sq'_sq]; linear_combination rt_sq)
theorem I1 : Tiso.oppLen 1 = sq' :=
  dsq _ _ _ _ _ sq'_pos.le (by rw [sq'_sq]; linear_combination rt_sq)
theorem I2 : Tiso.oppLen 2 = 2 :=
  dsq _ _ _ _ _ (by norm_num) (by norm_num)

theorem angI2 : Tiso.angleAt 2 = Real.pi / 6 := by
  have hs := sq'_pos
  have hc : Real.cos (Tiso.angleAt 2) = rt / 2 := by
    rw [W1.cos_core Tiso 2 2 sq' sq' I2 (by show Tiso.oppLen 0 = _; exact I0) (by show Tiso.oppLen 1 = _; exact I1) hs hs,
      div_eq_iff (by positivity)]
    have := sq'_sq
    have := rt_sq
    nlinarith
  refine Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ ?_
  show Real.cos (Tiso.angleAt 2) = _
  rw [hc, Real.cos_pi_div_six]; rfl

theorem angI01 : Tiso.angleAt 0 = Tiso.angleAt 1 := by
  have hs := sq'_pos
  have h0 : Real.cos (Tiso.angleAt 0) = (sq' ^ 2 + 2 ^ 2 - sq' ^ 2) / (2 * sq' * 2) :=
    W1.cos_core Tiso 0 sq' sq' 2 I0 (by show Tiso.oppLen 1 = _; exact I1) (by show Tiso.oppLen 2 = _; exact I2) hs (by norm_num)
  have h1 : Real.cos (Tiso.angleAt 1) = (2 ^ 2 + sq' ^ 2 - sq' ^ 2) / (2 * 2 * sq') :=
    W1.cos_core Tiso 1 sq' 2 sq' I1 (by show Tiso.oppLen 2 = _; exact I2) (by show Tiso.oppLen 0 = _; exact I0) (by norm_num) hs
  refine Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩ ?_
  show Real.cos (Tiso.angleAt 0) = Real.cos (Tiso.angleAt 1)
  rw [h0, h1]; ring

theorem angI0 : Tiso.angleAt 0 = 5 * Real.pi / 12 := by
  have := Erdos634.Laczkovich9.angle_sum3 Tiso
  rw [angI2, ← angI01] at this; linarith

theorem angI1 : Tiso.angleAt 1 = 5 * Real.pi / 12 := by rw [← angI01]; exact angI0

theorem hTFi : ∀ (k : Fin 3) (v : Fin 2), Tiso.pts k v ∈ cotFieldS (modelAngles (Erdos634.Draft.LaczFormal.T51h6.oneTile Tiso).model) := by
  have hr : rt ∈ cotFieldS (modelAngles (Erdos634.Draft.LaczFormal.T51h6.oneTile Tiso).model) := by
    have h6 : Real.pi / 6 ∈ modelAngles (Erdos634.Draft.LaczFormal.T51h6.oneTile Tiso).model := ⟨2, angI2.symm⟩
    have hl : Erdos634.Laczkovich.L1990A.lcot (Real.pi / 6) = rt := by
      unfold Erdos634.Laczkovich.L1990A.lcot
      rw [Real.cos_pi_div_six, Real.sin_pi_div_six]
      show Real.sqrt 3 / 2 / (1 / 2) = Real.sqrt 3
      ring
    exact Subfield.subset_closure ⟨_, h6, hl⟩
  have h1 : ((1 : ℝ)) ∈ cotFieldS (modelAngles (Erdos634.Draft.LaczFormal.T51h6.oneTile Tiso).model) := Subfield.one_mem _
  have h2 : ((2 : ℝ)) ∈ cotFieldS (modelAngles (Erdos634.Draft.LaczFormal.T51h6.oneTile Tiso).model) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num]; exact add_mem h1 h1
  have h0 : ((0 : ℝ)) ∈ cotFieldS (modelAngles (Erdos634.Draft.LaczFormal.T51h6.oneTile Tiso).model) := Subfield.zero_mem _
  have h2r : 2 + rt ∈ cotFieldS (modelAngles (Erdos634.Draft.LaczFormal.T51h6.oneTile Tiso).model) := add_mem h2 hr
  intro k v
  fin_cases k <;> fin_cases v <;> simp [Tiso, mkPt_zero, mkPt_one] <;> assumption

/-- Corner counts: corner 0 and 1 are `b`-angles (label 0), corner 2 is the `a`-angle (label 2). -/
def cI : Fin 3 → Fin 3 → ℕ := ![![1, 0, 0], ![1, 0, 0], ![0, 0, 1]]

/-- **Non-vacuity of `hkill_geo` (the (4,10,10)/24 residue tile).**  The conclusion `T3` is then exactly what the theorem delivers. -/
theorem hkill_witness :
    T3 (Tiso.angleAt 0) (Tiso.angleAt 1) (Tiso.angleAt 2)
      ((Erdos634.Draft.LaczFormal.T51h6.oneTile Tiso).model.angleAt 2)
      ((Erdos634.Draft.LaczFormal.T51h6.oneTile Tiso).model.angleAt 0)
      ((Erdos634.Draft.LaczFormal.T51h6.oneTile Tiso).model.angleAt 1) := by
  have hc := @Erdos634.Draft.LaczFormal.T51i3.hkill_geo 1 (Erdos634.Draft.LaczFormal.T51h6.oneTile Tiso) (by norm_num) Tiso rfl
    (by simp [Tiso, mkPt_one]) (by have := rt_pos; simp [Tiso, mkPt_one]; linarith) hTFi
    (n := 24) (by norm_num) ![10, 10, 4]
    (by
      intro l
      fin_cases l
      · show Tiso.angleAt 0 = _
        rw [angI0]; simp; ring
      · show Tiso.angleAt 1 = _
        rw [angI1]; simp; ring
      · show Tiso.angleAt 2 = _
        rw [angI2]; simp; ring)
    (fun i => Tiso.angleAt i) (Equiv.refl _) (fun i => rfl) (Erdos634.Laczkovich9.angle_sum3 Tiso)
    cI 2 0 1 (by decide) (by decide) (by decide)
    (by
      intro i
      fin_cases i
      · show Tiso.angleAt 0 = _
        simp [cI]; rfl
      · show Tiso.angleAt 1 = _
        simp [cI]; exact angI01.symm
      · show Tiso.angleAt 2 = _
        simp [cI]; rfl)
    (by
      refine ⟨by simp, Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp, by simp⟩)))⟩)
  simpa using hc

end Erdos634.Draft.LaczFormal.W3

#print axioms Erdos634.Draft.LaczFormal.W3.hkill_witness
