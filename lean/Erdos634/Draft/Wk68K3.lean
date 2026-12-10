import Mathlib
import Erdos634.Draft.Wk68K2
import Erdos634.Draft.Wk68J2

/-!
# Wk68K3: non-vacuity of `cond3_trapDecR` on the regular hexagon (item 15b)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
The regular hexagon `Wk53.hexC` (side 2) satisfies the hypotheses of Theorem 3.1 (iii): it is rational, `delta = 2 pi / 3` has `cos delta = -1/2`, all six angles equal `delta`
(`i = 0`, `j = 1`, `m = n = 2`: `2 (pi - delta) = 2 pi / 3`).  `cond3_witness`: its carrier is a finite union of rational symmetric trapezoids.
-/

namespace Erdos634.Draft.Wk68

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21
open Erdos634.CertCoord (mkPt)
open Erdos634.Draft.Wk53

theorem hex_side (j : Fin 6) : hexC.side j = 2 := by
  have h3 := s3_sq
  have hs := s3_pos
  unfold ConvPoly.side
  rw [dist_comm, dist_eq_norm]
  change ‖hexW (j + 1) - hexW j‖ = 2
  fin_cases j
  · show ‖hexW 1 - hexW 0‖ = _
    simp only [hexW]; norm_num
    exact norm_mkPt (by norm_num) (by nlinarith)
  · show ‖hexW 2 - hexW 1‖ = _
    simp only [hexW]; norm_num
    exact norm_mkPt (by norm_num) (by nlinarith)
  · show ‖hexW 3 - hexW 2‖ = _
    simp only [hexW]; norm_num
    exact norm_mkPt (by norm_num) (by nlinarith)
  · show ‖hexW 4 - hexW 3‖ = _
    simp only [hexW]; norm_num
    exact norm_mkPt (by norm_num) (by nlinarith)
  · show ‖hexW 5 - hexW 4‖ = _
    simp only [hexW]; norm_num
    exact norm_mkPt (by norm_num) (by nlinarith)
  · show ‖hexW 0 - hexW 5‖ = _
    simp only [hexW]; norm_num
    exact norm_mkPt (by norm_num) (by nlinarith)

theorem hexC_rational : RationalPoly hexC := by
  intro i j
  exact ⟨1, 1, one_pos, one_pos, by rw [hex_side i, hex_side j]⟩

theorem hexC_angle (j : Fin 6) : hexC.angle j = 2 * Real.pi / 3 := by
  rw [← conv_intAngle]; exact hex_corner j

theorem cond3_witness : ∃ u0 : ℝ, 0 < u0 ∧ ∃ k, TrapDecR u0 (Real.pi - 2 * Real.pi / 3) (2 * Real.pi / 3) hexC.carrier k := by
  refine cond3_trapDecR hexC hexC_rational (rc := -1 / 2) ?_ ?_ 0 1 (by decide) (fun k _ _ => hexC_angle k) 2 2 ?_ ?_
  · have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  · intro h; have := Real.pi_pos; linarith
  · rw [hexC_angle]; push_cast; ring
  · rw [hexC_angle]; push_cast; ring

end Erdos634.Draft.Wk68
