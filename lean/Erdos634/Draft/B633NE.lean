import Mathlib
import Erdos634.Draft.B633ND
import Erdos634.Draft.B633NA

/-!
# B633N batch E: Prop 27 (non-square half, modulo the named hypothesis `E20`) and Prop 29 (2) for every real dissection

NOTE, UNAUDITED.  Credit: Michael Beeson, Miklos Laczkovich, Yan X. Zhang (Props 20, 27, 29); Beeson (arXiv 1206.2229, Thms 4 and 9: here Theorem 4 is
`BeesonMap27c.t10_dis` via `B633NA.thm4hyp`, and the area formula (13) of Theorem 9 is DERIVED in the form `rho = s^2 (2 - s^2)(3 - s^2)`);
Laczkovich (DM 140 Thm 2.4); Beeson-Rosu, Roșu, Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.

* `prop27_ns`: tile `(alpha, (pi - 3 alpha)/2, (pi + alpha)/2)` at vertices 0, 1, 2, target `(alpha, 2 alpha, pi - 3 alpha)`, `sin(alpha/2) = q` rational,
  `0 < alpha < pi/3`: `E20` => `N` is not a square.  (`rho = s^2 (2 - s^2)(3 - s^2)`, `s = 2 q`; the printed proof quotes Beeson's Theorem 9 for this formula.)
* `case7_ns`: Prop 29 (2) in the direction needed for Theorem 1 (7): for a congruent dissection with tile `(alpha, beta, 2 alpha + beta)`, `3 alpha + 2 beta = pi`, and
  target `(2 alpha, beta, alpha + beta)`, and any integers `M, K` with `2 sin(alpha/2) = M/K`: if `2 K^2 - M^2` is not a square then `N` is not a square.
-/

open Real Erdos634.Geometry
open Erdos634.Draft.BeesonOther633A Erdos634.Draft.B633NC Erdos634.Draft.B633ND Erdos634.Geometry.A1Field

namespace Erdos634.Draft.B633NE

variable {N : ℕ}

theorem prop27_ns (hE : E20) (D : CongruentDissection N) {α : ℝ} (q : ℚ) (hα : 0 < α) (h1 : α < π / 3)
    (hq : sin (α / 2) = q)
    (m0 : D.model.angleAt 0 = α) (m1 : D.model.angleAt 1 = (π - 3 * α) / 2) (m2 : D.model.angleAt 2 = (π + α) / 2)
    (t0 : D.target.angleAt 0 = α) (t1 : D.target.angleAt 1 = 2 * α) (t2 : D.target.angleAt 2 = π - 3 * α) :
    ¬ IsSquare N := by
  intro hN
  have hpi := pi_pos
  have hθ0 : 0 < α / 2 := by linarith
  have hqpos : (0 : ℝ) < q := by rw [← hq]; exact sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hq0 : 0 < q := by exact_mod_cast hqpos
  have hcpos : 0 < cos (α / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  set c := cos (α / 2) with hcdef
  have hc2 : c ^ 2 = 1 - (q : ℝ) ^ 2 := by
    have := sin_sq_add_cos_sq (α / 2); rw [hq] at this; linarith
  have hsα : sin α = 2 * q * c := by
    rw [show α = 2 * (α / 2) by ring, sin_two_mul, hq]
    try ring
  have hcα : cos α = 1 - 2 * (q : ℝ) ^ 2 := by
    have := B633NB.cos_two_eq (α / 2); rw [show 2 * (α / 2) = α by ring, hq] at this; exact this
  have hsβ : sin ((π - 3 * α) / 2) = c * (1 - 4 * (q : ℝ) ^ 2) := by
    rw [show (π - 3 * α) / 2 = π / 2 - 3 * (α / 2) by ring, sin_pi_div_two_sub, cos_three_mul]
    linear_combination (4 * c) * hc2
  have hsγ : sin ((π + α) / 2) = c := by
    rw [show (π + α) / 2 = π / 2 + α / 2 by ring, sin_add, sin_pi_div_two, cos_pi_div_two]; ring
  have hs3 : sin (π - 3 * α) = 3 * sin α - 4 * sin α ^ 3 := by rw [sin_pi_sub, sin_three_mul]
  have hs2 : sin (2 * α) = 2 * sin α * cos α := sin_two_mul α
  -- rational circumdiameter ratio
  have hsαne : sin α ≠ 0 := (sin_pos_of_pos_of_lt_pi hα (by linarith)).ne'
  have hq12 : (q : ℝ) < 1 / 2 := by
    rw [← hq, ← sin_pi_div_six]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hc1 : (1 - 4 * (q : ℝ) ^ 2) ≠ 0 := by nlinarith
  have hcm : ∀ j, ∃ r : ℚ, (r : ℝ) = sin (D.model.angleAt j) / sin (D.model.angleAt 0) := by
    intro j
    fin_cases j
    · exact ⟨1, by simp [m0, hsαne]⟩
    · refine ⟨(1 - 4 * q ^ 2) / (2 * q), ?_⟩
      show _ = sin (D.model.angleAt 1) / sin (D.model.angleAt 0)
      rw [m1, m0, hsβ, hsα]; push_cast; field_simp
    · refine ⟨1 / (2 * q), ?_⟩
      show _ = sin (D.model.angleAt 2) / sin (D.model.angleAt 0)
      rw [m2, m0, hsγ, hsα]; push_cast; field_simp
  have hsides := model_sides_rat D 0 hcm
  obtain ⟨r0, hr0⟩ := target_side_rat D 0 hsides 0
  have hm : circD D.target / circD D.model = r0 := circ_ratio D 0 0 r0 hr0 (by rw [t0, m0])
  -- rho
  have hρ : Psin D.target = ((8 * q ^ 2 * (1 - 2 * q ^ 2) * (3 - 4 * q ^ 2) : ℚ) : ℝ) * Psin D.model := by
    have e1 : Psin D.target = sin α * sin (2 * α) * sin (π - 3 * α) := by unfold Psin; rw [t0, t1, t2]
    have e2 : Psin D.model = sin α * sin ((π - 3 * α) / 2) * sin ((π + α) / 2) := by unfold Psin; rw [m0, m1, m2]
    rw [e1, e2, hs3, hs2, hsβ, hsγ, hcα, hsα]
    push_cast
    linear_combination (256 * c ^ 3 * (q : ℝ) ^ 5 * (2 * (q : ℝ) ^ 2 - 1)) * hc2
  obtain ⟨u, hu⟩ := rho_sq D r0 _ hm hρ hN
  -- E20 with t = 2 q
  have hq2 : (2 * q) ≠ 0 := by positivity
  apply hE (2 * q) (u / (2 * q))
  rw [div_pow, ← hu]
  field_simp
  ring

/-- **Prop 29 (2), the direction used in Theorem 1 (7):** `N` square implies `2 K^2 - M^2` square, for any `M/K = 2 sin(alpha/2)`.  The hypotheses are exactly those of
Beeson's Theorem 4 (here DERIVED, `B633NA.thm4hyp`): tile `(alpha, beta, 2 alpha + beta)`, `3 alpha + 2 beta = pi`, target `(2 alpha, beta, alpha + beta)`. -/
theorem case7_ns (D : CongruentDissection N) {α β : ℝ} (hrel : 3 * α + 2 * β = π)
    (hmod : [α, β, π - α - β].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2])
    (htar : [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm [2 * α, β, α + β])
    (M K : ℤ) (hK : K ≠ 0) (hMK : 2 * sin (α / 2) = (M : ℝ) / K) (hns : ¬ IsSquare (2 * K ^ 2 - M ^ 2)) :
    ¬ IsSquare N := by
  rintro ⟨w, hw⟩
  obtain ⟨m, k, hk, hmk, hN⟩ := Erdos634.Draft.B633NA.thm4hyp D α β hrel hmod htar
  have hKr : (K : ℝ) ≠ 0 := by exact_mod_cast hK
  have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hMk : M * k = m * K := by
    have : (M : ℝ) * k = m * K := by
      have h2 : (M : ℝ) / K = (m : ℝ) / k := by rw [← hMK, hmk]
      field_simp at h2; linarith
    exact_mod_cast this
  have hX : (2 * K ^ 2 - M ^ 2) * k ^ 2 = K ^ 2 * (N : ℤ) := by
    have h1 : (N : ℤ) = 2 * k ^ 2 - m ^ 2 := by linarith
    rw [h1]
    have : M ^ 2 * k ^ 2 = m ^ 2 * K ^ 2 := by rw [← mul_pow, ← mul_pow, hMk]
    linear_combination (-1 : ℤ) * this
  apply hns
  apply Rat.isSquare_intCast_iff.mp
  have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  refine ⟨(K * w : ℤ) / k, ?_⟩
  have hXq : (((2 * K ^ 2 - M ^ 2) * k ^ 2 : ℤ) : ℚ) = ((K ^ 2 * (N : ℤ) : ℤ) : ℚ) := by rw [hX]
  push_cast at hXq ⊢
  have hNw : (N : ℚ) = w * w := by exact_mod_cast hw
  rw [hNw] at hXq
  field_simp
  linear_combination hXq

#print axioms prop27_ns
#print axioms case7_ns

end Erdos634.Draft.B633NE
