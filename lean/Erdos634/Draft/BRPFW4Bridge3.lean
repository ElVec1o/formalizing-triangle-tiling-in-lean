import Mathlib
import Erdos634.Draft.BRPFW4Bridge2

/-!
Credit: Michael Beeson and Rosu (Lemma 33), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4, blocker 2 (M3c): a functional vanishing along `j0` has the sign of `cross j0`  (NOTE/UNAUDITED)
The side of the ray `U W` on which a tile lies is read off `cross j0 (Y - U)`; after the normalising isometry (which may reverse orientation) the same information is the sign of `FXG - lv 0`.
`west_side_sign`: if a linear functional `ψ` vanishes on the unit vector `j0`, `ψ(c ev) > 0` and `cross j0 ev < 0`, then `ψ Z < 0` whenever `cross j0 Z > 0` (orientation-free).
-/

open scoped Classical

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.MarchInduction

theorem decomp_unit {j0 : Plane} (hj0 : j0 0 ^ 2 + j0 1 ^ 2 = 1) (z : Plane) :
    z = ((j0 0 * z 0 + j0 1 * z 1) : ℝ) • j0 + (cross j0 z) • (mkPt (-(j0 1)) (j0 0)) := by
  unfold cross
  refine plane_ext ?_ ?_
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]
    linear_combination (-(z 0)) * hj0
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one]
    linear_combination (-(z 1)) * hj0

theorem lin_cross_form {ψ : Plane →ₗ[ℝ] ℝ} {j0 : Plane} (hj0 : j0 0 ^ 2 + j0 1 ^ 2 = 1) (hψ : ψ j0 = 0) (z : Plane) :
    ψ z = cross j0 z * ψ (mkPt (-(j0 1)) (j0 0)) := by
  conv_lhs => rw [decomp_unit hj0 z]
  rw [map_add, map_smul, map_smul, hψ]
  simp

theorem west_side_sign {ψ : Plane →ₗ[ℝ] ℝ} {j0 ev Z : Plane} (hj0 : j0 0 ^ 2 + j0 1 ^ 2 = 1) (hψ : ψ j0 = 0)
    {c : ℝ} (hc : 0 < c) (hcev : 0 < ψ (c • ev)) (hcross : cross j0 ev < 0) (hZ : 0 < cross j0 Z) : ψ Z < 0 := by
  have h1 := lin_cross_form hj0 hψ ev
  have h2 := lin_cross_form hj0 hψ Z
  rw [map_smul, h1, smul_eq_mul] at hcev
  have hJ : ψ (mkPt (-(j0 1)) (j0 0)) < 0 := by
    by_contra hnn
    push_neg at hnn
    nlinarith [mul_pos hc (neg_pos.mpr hcross)]
  rw [h2]
  nlinarith

end Erdos634.Draft.BRPFW4
