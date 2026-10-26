import Mathlib
import Erdos634.Draft.B633NI

/-!
# B633NL5: Examples 6.1 and 6.2 of Beeson-Laczkovich-Zhang (Erdos 633, arXiv 2604.03609 v3) recomputed, and Lemma 24 "tan defined"

NOTE, UNAUDITED.  Credit: Michael Beeson, Miklos Laczkovich, Yan X. Zhang (Examples 6.1, 6.2, Lemma 24), Beeson-Rosu, Bonfioli, Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.

Example 6.1: tile `R = (3,5,7)`, `cos alpha = 13/14`, `sin alpha = 3 sqrt 3 / 14`, `sin 2 alpha = 78 sqrt 3 / 14^2`; `T = (2 alpha, 2 beta, pi/3)` has side proportion `39 : 55 : 49` and `S = (2 alpha, pi/3 - 2 alpha, 2 pi/3)` has `39 : 16 : 49`.
Example 6.2 (`t = 2`): `sin(A/2) = 1/7`, `cos(A/2) = 4 sqrt 3 / 7`, `sin A = 8 sqrt 3 / 49`, `cos A = 47/49`, `sin 2A = 752 sqrt 3 / 49^2`, `sin 3A = 51480 sqrt 3 / 49^3`; `T`: `2401 : 4606 : 6435`;
`R = (A, pi/3 - A, 2pi/3)`: `16 : 39 : 49`; `S = (A, pi/2 - 3A/2, pi/2 + A/2)`: `14 : 45 : 49`.
The tile COUNTS of the examples (3575, 126720; 31203926019578312) are checked as the AREA identity `(Heron product of the target sides at the stated scale) = N^2 (Heron product of the tile sides)`, i.e. `N = Area(T)/Area(tile)`
(`heron a b c = (a+b+c)(-a+b+c)(a-b+c)(a+b-c) = 16 Area^2`), which is necessary for ANY tiling.  Note: the printed number 31203926019578312 of Example 6.2 is the count for the GROUP 1 tile `S` (`= 13442 * 1523606^2`, `13442 = Area(T)/Area(S)`);
it is NOT of the form `15510 k^2` of the Group 2 tile `R` (`15510 = Area(T)/Area(R)`), although the text ("the first tiling") does not name the tile.  The existence of the 3575-tile tiling of Example 6.1 is `B633NL5b`.
-/

open Real

namespace Erdos634.Draft.B633NL5

/-- Heron product: `16 Area^2` -/
def heron (a b c : ℤ) : ℤ := (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)

theorem sq3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)

/-! ### Example 6.1 -/

noncomputable def α61 : ℝ := arccos (13 / 14)

theorem cos_α61 : cos α61 = 13 / 14 := Real.cos_arccos (by norm_num) (by norm_num)

theorem sin_α61 : sin α61 = 3 * √3 / 14 := by
  unfold α61
  rw [Real.sin_arccos]
  rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
  have := sq3
  nlinarith

theorem α61_pos : 0 < α61 := Real.arccos_pos.mpr (by norm_num)

theorem ex61_sin2α : sin (2 * α61) = 78 * √3 / 196 := by
  rw [Real.sin_two_mul, sin_α61, cos_α61]; ring

theorem ex61_cos2α : cos (2 * α61) = 71 / 98 := by
  rw [Real.cos_two_mul, cos_α61]; norm_num

theorem ex61_sinβ : sin (π / 3 - α61) = 5 * √3 / 14 := by
  rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three, sin_α61, cos_α61]
  have := sq3
  nlinarith

theorem ex61_cosβ : cos (π / 3 - α61) = 11 / 14 := by
  rw [Real.cos_sub, Real.sin_pi_div_three, Real.cos_pi_div_three, sin_α61, cos_α61]
  have := sq3
  nlinarith

/-- `T = (2 alpha, 2 beta, pi/3)` has side proportion `39 : 55 : 49` (`c = sqrt 3 / 98`) -/
theorem ex61_T : sin (2 * α61) = 39 * (√3 / 98) ∧ sin (2 * (π / 3 - α61)) = 55 * (√3 / 98) ∧
    sin (π / 3) = 49 * (√3 / 98) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ex61_sin2α]; ring
  · rw [Real.sin_two_mul, ex61_sinβ, ex61_cosβ]; ring
  · rw [Real.sin_pi_div_three]; ring

/-- `S = (2 alpha, pi/3 - 2 alpha, 2 pi/3)` has side proportion `39 : 16 : 49` -/
theorem ex61_S : sin (2 * α61) = 39 * (√3 / 98) ∧ sin (π / 3 - 2 * α61) = 16 * (√3 / 98) ∧
    sin (2 * π / 3) = 49 * (√3 / 98) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ex61_sin2α]; ring
  · rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three, ex61_sin2α, ex61_cos2α]; ring
  · rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]; ring

/-- the angles of `T` and `S` add up to `pi` -/
theorem ex61_angle_sums : 2 * α61 + 2 * (π / 3 - α61) + π / 3 = π ∧
    2 * α61 + (π / 3 - 2 * α61) + 2 * π / 3 = π := by
  constructor <;> ring

/-- the tile `(3,5,7)`: `7^2 = 3^2 + 5^2 + 3 * 5`, i.e. `cos gamma = -1/2`, `gamma = 2 pi/3`; and `sin alpha : sin beta : sin gamma = 3 : 5 : 7` -/
theorem ex61_tile : (7 : ℝ) ^ 2 = 3 ^ 2 + 5 ^ 2 + 3 * 5 ∧ sin α61 = 3 * (√3 / 14) ∧ sin (π / 3 - α61) = 5 * (√3 / 14) ∧
    sin (2 * π / 3) = 7 * (√3 / 14) := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rw [sin_α61]; ring
  · rw [ex61_sinβ]; ring
  · rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]; ring

/-- the printed tile counts: `3575 = 143 * 5^2` (area identity, `T` at scale 5 against the tile `(3,5,7)`), `126720 = 192^2 * 55/16` (`T` at scale 192, tile `(39,16,49)`) -/
theorem ex61_counts :
    heron 195 245 275 = 3575 ^ 2 * heron 3 5 7 ∧ 3575 = 143 * 5 ^ 2 ∧
    heron (192 * 39) (192 * 49) (192 * 55) = 126720 ^ 2 * heron 39 16 49 := by
  refine ⟨?_, by norm_num, ?_⟩ <;> norm_num [heron]

theorem ex61_ratio_143 : heron 39 49 55 = 143 ^ 2 * heron 3 5 7 := by norm_num [heron]

/-! ### Example 6.2 (t = 2) -/

noncomputable def A62 : ℝ := 2 * arcsin (1 / 7)

theorem sinhalf62 : sin (A62 / 2) = 1 / 7 := by
  unfold A62; rw [show 2 * arcsin (1 / 7) / 2 = arcsin (1 / 7) by ring]
  exact Real.sin_arcsin (by norm_num) (by norm_num)

theorem coshalf62 : cos (A62 / 2) = 4 * √3 / 7 := by
  unfold A62; rw [show 2 * arcsin (1 / 7) / 2 = arcsin (1 / 7) by ring, Real.cos_arcsin]
  rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
  have := sq3
  nlinarith

theorem sinA62 : sin A62 = 8 * √3 / 49 := by
  have : A62 = 2 * (A62 / 2) := by ring
  rw [this, Real.sin_two_mul, sinhalf62, coshalf62]; ring

theorem cosA62 : cos A62 = 47 / 49 := by
  have : A62 = 2 * (A62 / 2) := by ring
  rw [this, Real.cos_two_mul', sinhalf62, coshalf62]
  have := sq3
  nlinarith

theorem sin2A62 : sin (2 * A62) = 752 * √3 / 49 ^ 2 := by
  rw [Real.sin_two_mul, sinA62, cosA62]; ring

theorem sin3A62 : sin (3 * A62) = 51480 * √3 / 49 ^ 3 := by
  rw [Real.sin_three_mul, sinA62]
  have := sq3
  have h2 : (8 * √3 / 49) ^ 3 = 8 ^ 3 * (√3 * √3) * √3 / 49 ^ 3 := by ring
  rw [h2, this]; ring

/-- `T = (A, 2A, 3 pi - ...)`: side proportion `2401 : 4606 : 6435` -/
theorem ex62_T : sin A62 = 2401 * (8 * √3 / 49 ^ 3) ∧ sin (2 * A62) = 4606 * (8 * √3 / 49 ^ 3) ∧
    sin (3 * A62) = 6435 * (8 * √3 / 49 ^ 3) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sinA62]; ring
  · rw [sin2A62]; ring
  · rw [sin3A62]; ring

/-- `R = (A, pi/3 - A, 2pi/3)`: `16 : 39 : 49` -/
theorem ex62_R : sin A62 = 16 * (√3 / 98) ∧ sin (π / 3 - A62) = 39 * (√3 / 98) ∧ sin (2 * π / 3) = 49 * (√3 / 98) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sinA62]; ring
  · rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three, sinA62, cosA62]; ring
  · rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]; ring

/-- `S = (A, pi/2 - 3A/2, pi/2 + A/2)`: `14 : 45 : 49` -/
theorem ex62_S : sin A62 = 14 * (4 * √3 / 343) ∧ sin (π / 2 - 3 * A62 / 2) = 45 * (4 * √3 / 343) ∧
    sin (π / 2 + A62 / 2) = 49 * (4 * √3 / 343) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sinA62]; ring
  · rw [Real.sin_pi_div_two_sub, show 3 * A62 / 2 = 3 * (A62 / 2) by ring, Real.cos_three_mul, coshalf62]
    have := sq3
    have h2 : (4 * √3 / 7) ^ 3 = 4 ^ 3 * (√3 * √3) * √3 / 7 ^ 3 := by ring
    rw [h2, this]; ring
  · rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two, coshalf62]; ring

theorem ex62_angle_sums : A62 + (π / 3 - A62) + 2 * π / 3 = π ∧ A62 + (π / 2 - 3 * A62 / 2) + (π / 2 + A62 / 2) = π := by
  constructor <;> ring

/-- Heron identities for the printed counts: `Area(T)/Area(R) = 15510`, `Area(T)/Area(S) = 13442`; the printed `N = 31203926019578312 = 13442 * 1523606^2` is the area count of the Group 1 tile `S` at the scale
`T = 1523606 * (2401, 4606, 6435)` against `S = (14, 45, 49)`. -/
theorem ex62_counts :
    heron 2401 4606 6435 = 15510 ^ 2 * heron 16 39 49 ∧ heron 2401 4606 6435 = 13442 ^ 2 * heron 14 45 49 ∧
    (31203926019578312 : ℤ) = 13442 * 1523606 ^ 2 ∧
    heron (2401 * 1523606) (4606 * 1523606) (6435 * 1523606) = 31203926019578312 ^ 2 * heron 14 45 49 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [heron]

/-- the Group 2 tile cannot give the printed number: `31203926019578312 / 15510` is not an integer. -/
theorem ex62_not_R : ¬ (15510 : ℤ) ∣ 31203926019578312 := by norm_num

/-! ### Lemma 24 with "tan defined" -/

/-- **Lemma 24 as printed**: `theta` a rational multiple of `pi` with `tan theta` DEFINED (`cos theta /= 0`) and `tan^2 theta` rational: `tan^2 theta in {0, 1/3, 1, 3}`. -/
theorem lemma24_defined {θ : ℝ} (hθ : ∃ r : ℚ, θ = r * π) (hc : cos θ ≠ 0) (ht : ∃ q : ℚ, tan θ ^ 2 = q) :
    tan θ ^ 2 ∈ ({0, 1 / 3, 1, 3} : Set ℝ) := Erdos634.Draft.B633NB.lemma24 hθ ht

/-- witnesses: the hypotheses hold for `theta = pi/6` (`tan^2 = 1/3`), `pi/4` (`1`), `pi/3` (`3`), `0` (`0`) -/
theorem lemma24_witness :
    ∃ θ : ℝ, (∃ r : ℚ, θ = r * π) ∧ cos θ ≠ 0 ∧ (∃ q : ℚ, tan θ ^ 2 = q) ∧ tan θ ^ 2 = 1 / 3 := by
  refine ⟨π / 6, ⟨1 / 6, by push_cast; ring⟩, ?_, ⟨1 / 3, by
    rw [Real.tan_pi_div_six]; push_cast
    rw [div_pow, one_pow]; rw [sq_sqrt (by norm_num)]⟩, ?_⟩
  · rw [Real.cos_pi_div_six]; positivity
  · rw [Real.tan_pi_div_six, div_pow, one_pow, sq_sqrt (by norm_num)]

end Erdos634.Draft.B633NL5

#print axioms Erdos634.Draft.B633NL5.ex61_T
#print axioms Erdos634.Draft.B633NL5.ex61_S
#print axioms Erdos634.Draft.B633NL5.ex61_counts
#print axioms Erdos634.Draft.B633NL5.ex62_T
#print axioms Erdos634.Draft.B633NL5.ex62_R
#print axioms Erdos634.Draft.B633NL5.ex62_S
#print axioms Erdos634.Draft.B633NL5.ex62_counts
#print axioms Erdos634.Draft.B633NL5.lemma24_defined
#print axioms Erdos634.Draft.B633NL5.lemma24_witness
