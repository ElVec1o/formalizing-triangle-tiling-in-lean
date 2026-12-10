import Mathlib
import Erdos634.Draft.Wk44H

/-!
# Wk44K: the heart of Theorem 14, second half: a complex embedding that sends `cot alpha` to a real number is real on `cot beta`, `cot gamma` (2026-11-26)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), proof of Theorem 14, second half, p. 292).

Printed: "`phi(cot alpha) = u` real gives `|phi(x)| = 1` [`x = e^{i alpha}`]; since `x^n y^k = z` and `phi(z) = z`, `|phi(y)| = 1`; hence `phi(cot beta)` is real, and `phi(cot gamma) = -phi(cot(alpha + beta))` is real."
`conj_main` is this, for a subfield `S` of `C` and `sigma : S -> C`: the three exponentials `w_a, w_b, w_c` (`w_a w_b w_c = -1`, since the angles add up to `pi`), `z = w_a^{n_a} w_b^{n_b} w_c^{n_c}` with `sigma z = z`, `|z| = 1`, and `n_b != n_c`
(the print's "`k != 0`", after eliminating `w_c`: `z (w_a w_b)^{n_c} = (-1)^{n_c} w_a^{n_a} w_b^{n_b}`).  Conclusion: `sigma(cot beta)` and `sigma(cot gamma)` are real.
-/

namespace Erdos634.Draft.Wk44K

open Erdos634.Draft.Wk44H

theorem conj_main (S : Subfield ℂ) (σ : S →+* ℂ) (θa θb θc : ℝ)
    (hsa : Real.sin θa ≠ 0) (hsb : Real.sin θb ≠ 0) (hsc : Real.sin θc ≠ 0)
    (hprod : E θa * E θb * E θc = -1) (na nb nc : ℕ) (hne : nb ≠ nc)
    (z : ℂ) (hz : z = E θa ^ na * E θb ^ nb * E θc ^ nc) (hzn : ‖z‖ = 1)
    (hI : Complex.I ∈ S) (hwa : E θa ∈ S) (hwb : E θb ∈ S) (hwc : E θc ∈ S) (hzS : z ∈ S)
    (hxa : ((Real.cos θa / Real.sin θa : ℝ) : ℂ) ∈ S) (hxb : ((Real.cos θb / Real.sin θb : ℝ) : ℂ) ∈ S)
    (hxc : ((Real.cos θc / Real.sin θc : ℝ) : ℂ) ∈ S)
    (hσI : σ ⟨Complex.I, hI⟩ = Complex.I) (hσz : σ ⟨z, hzS⟩ = z) (u : ℝ)
    (hσxa : σ ⟨((Real.cos θa / Real.sin θa : ℝ) : ℂ), hxa⟩ = (u : ℂ)) :
    (σ ⟨((Real.cos θb / Real.sin θb : ℝ) : ℂ), hxb⟩).im = 0 ∧ (σ ⟨((Real.cos θc / Real.sin θc : ℝ) : ℂ), hxc⟩).im = 0 := by
  let A : S := ⟨E θa, hwa⟩
  let B : S := ⟨E θb, hwb⟩
  let C : S := ⟨E θc, hwc⟩
  let Wa := σ A
  let Wb := σ B
  let Wc := σ C
  -- the relations `x (w^2 - 1) = i (w^2 + 1)` transported by sigma
  have rel : ∀ (θ : ℝ) (hs : Real.sin θ ≠ 0) (hw : E θ ∈ S) (hx : ((Real.cos θ / Real.sin θ : ℝ) : ℂ) ∈ S),
      σ ⟨((Real.cos θ / Real.sin θ : ℝ) : ℂ), hx⟩ * (σ ⟨E θ, hw⟩ ^ 2 - 1) = Complex.I * (σ ⟨E θ, hw⟩ ^ 2 + 1) := by
    intro θ hs hw hx
    have h1 : (⟨((Real.cos θ / Real.sin θ : ℝ) : ℂ), hx⟩ : S) * ((⟨E θ, hw⟩ : S) ^ 2 - 1) =
        (⟨Complex.I, hI⟩ : S) * ((⟨E θ, hw⟩ : S) ^ 2 + 1) := by
      apply Subtype.ext
      simpa using cot_rel θ hs
    have h2 := congrArg σ h1
    simp only [map_mul, map_sub, map_add, map_pow, map_one] at h2
    rw [hσI] at h2
    exact h2
  -- norms
  have hWa2 : ‖σ A ^ 2‖ = 1 := by
    have := rel θa hsa hwa hxa
    rw [hσxa] at this
    exact norm_eq_one_of_rel u _ this
  have hWa : ‖Wa‖ = 1 := by
    have : ‖Wa‖ ^ 2 = 1 := by rw [← norm_pow]; exact hWa2
    nlinarith [norm_nonneg Wa]
  have hprodσ : Wa * Wb * Wc = -1 := by
    have h1 : A * B * C = -1 := by
      apply Subtype.ext
      simpa using hprod
    have := congrArg σ h1
    simpa using this
  have hzσ : z = Wa ^ na * Wb ^ nb * Wc ^ nc := by
    have h1 : (⟨z, hzS⟩ : S) = A ^ na * B ^ nb * C ^ nc := by
      apply Subtype.ext
      simpa using hz
    have := congrArg σ h1
    rw [hσz] at this
    simpa using this
  have hr0 : 0 < ‖Wb‖ := by
    rw [norm_pos_iff]
    intro h0
    rw [h0] at hprodσ
    simp at hprodσ
  have hsc' : ‖Wc‖ = ‖Wb‖⁻¹ := by
    have := congrArg norm hprodσ
    rw [norm_mul, norm_mul, hWa, norm_neg, norm_one, one_mul] at this
    exact (eq_inv_of_mul_eq_one_right this)
  have hrb : ‖Wb‖ = 1 := by
    by_contra hr1
    have h1 : ‖z‖ = ‖Wb‖ ^ nb * (‖Wb‖⁻¹) ^ nc := by
      rw [hzσ, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, hWa, hsc', one_pow, one_mul]
    rw [hzn, inv_pow] at h1
    have h2 : ‖Wb‖ ^ nb = ‖Wb‖ ^ nc := by
      have hne0 : ‖Wb‖ ^ nc ≠ 0 := pow_ne_zero _ hr0.ne'
      field_simp at h1
      linarith
    exact hne (pow_right_injective₀ hr0 hr1 h2)
  have hrc : ‖Wc‖ = 1 := by rw [hsc', hrb]; simp
  refine ⟨?_, ?_⟩
  · have := rel θb hsb hwb hxb
    exact im_eq_zero_of_rel _ _ (by rw [norm_pow]; show ‖Wb‖ ^ 2 = 1; rw [hrb]; norm_num) this
  · have := rel θc hsc hwc hxc
    exact im_eq_zero_of_rel _ _ (by rw [norm_pow]; show ‖Wc‖ ^ 2 = 1; rw [hrc]; norm_num) this

end Erdos634.Draft.Wk44K

#print axioms Erdos634.Draft.Wk44K.conj_main
