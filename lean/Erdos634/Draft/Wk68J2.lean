import Mathlib
import Erdos634.Draft.Wk68J
import Erdos634.Draft.Wk68I2
import Erdos634.Draft.Wk53S

/-!
# Wk68J2: non-vacuity of `lemma8R` on the regular hexagon with undesirable vertices (item 15b)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
`Wk53.hexG` (regular hexagon of side 2, `gamma = 2 pi / 3`, `delta = pi / 3`, labels `(2,0)` at two vertices = undesirable with `r < p`, `mu = 4`) has all sides `2` (rational, `u0 = 1`) and
`cos (pi/3) = 1/2`.  `lemma8R_witness`: its region is a finite union of RATIONAL trapezoids; the step `delStepR` fires on it (`hexG_stepR`), so the rational deletion step is exercised, not only the base case.
-/

namespace Erdos634.Draft.Wk68

open Erdos634.Geometry Erdos634.Draft.Wk48 Erdos634.Draft.LaczFormal4E
open Erdos634.CertCoord (mkPt)
open Erdos634.Draft.Wk53

theorem ratSides_hexG : RatSides 1 hexG.P.v := by
  have h3 := s3_sq
  have hs := s3_pos
  intro (j : Fin 6)
  show ∃ q : ℚ, ‖hexW (j + 1) - hexW j‖ = (q : ℝ) * 1
  refine ⟨2, ?_⟩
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

theorem hexG_stepR : ∃ A' : PolyG (2 * Real.pi / 3) (Real.pi / 3), A'.mu < hexG.mu ∧ RatSides 1 A'.P.v ∧
    ((∃ k, TrapDecR 1 (2 * Real.pi / 3) (Real.pi / 3) (loopRegion A'.P) k) →
      ∃ k, TrapDecR 1 (2 * Real.pi / 3) (Real.pi / 3) (loopRegion hexG.P) k) :=
  delStepR one_pos (rc := 1 / 2) (by rw [Real.cos_pi_div_three]; norm_num) hexG_ok.1 hexG_ok.2.1 hexG_ok.2.2.1 hexG ratSides_hexG hexG_undes

theorem lemma8R_witness : ∃ k, TrapDecR 1 (2 * Real.pi / 3) (Real.pi / 3) (loopRegion hexG.P) k :=
  lemma8R hexG_ok.1 hexG_ok.2.1 hexG_ok.2.2.1 hexG_ok.2.2.2 one_pos (rc := 1 / 2) (by rw [Real.cos_pi_div_three]; norm_num) hexG ratSides_hexG

end Erdos634.Draft.Wk68
