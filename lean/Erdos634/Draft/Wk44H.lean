import Mathlib

/-!
# Wk44H: complex exponentials for Theorem 14, second half (2026-11-26)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), proof of Theorem 14, second half, p. 292).

Printed: "Let `x = e^{i alpha}, y = e^{i beta}, z = e^{i delta}`; then `n alpha + k beta = delta` gives `x^n y^k = z`.  Since `cot delta = i(z + z^{-1})/(z - z^{-1}) in F` we have `z in F-bar` ...  For every `c in C`, `i(c + c^{-1})/(c - c^{-1})`
is real if and only if `|c| = 1` and `c != +-1`."
Here: with `w = e^{i theta}`, `cot theta * (w^2 - 1) = i (w^2 + 1)` (`cot_rel`); a complex number `y` and a real `r` with `r (y - 1) = i (y + 1)` have `|y| = 1` (`norm_eq_one_of_rel`);
conversely `|y| = 1` and `x (y - 1) = i (y + 1)` make `x` real (`im_eq_zero_of_rel`; `y != 1` is automatic).  `E` is `theta -> e^{i theta}`.
-/

namespace Erdos634.Draft.Wk44H

open Complex

/-- `e^{i theta}` -/
noncomputable def E (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

theorem norm_E (θ : ℝ) : ‖E θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

theorem E_add (a b : ℝ) : E (a + b) = E a * E b := by
  unfold E
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem E_nat_mul (n : ℕ) (a : ℝ) : E (n * a) = E a ^ n := by
  unfold E
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem E_pi : E Real.pi = -1 := by
  unfold E
  exact Complex.exp_pi_mul_I

theorem E_ne_zero (θ : ℝ) : E θ ≠ 0 := Complex.exp_ne_zero _

/-- `cot theta * (w^2 - 1) = i (w^2 + 1)` for `w = e^{i theta}`, whenever `sin theta != 0` -/
theorem cot_rel (θ : ℝ) (hs : Real.sin θ ≠ 0) :
    ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * (E θ ^ 2 - 1) = Complex.I * (E θ ^ 2 + 1) := by
  have hE : E θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    unfold E
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h1 : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hs' : (Real.sin θ : ℂ) ≠ 0 := by exact_mod_cast hs
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [hE, Complex.ofReal_div, div_mul_eq_mul_div, div_eq_iff hs']
  linear_combination ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) * h1 - ((Real.cos θ : ℂ) * (Real.sin θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 3 * Complex.I) * hI

/-- `r (y - 1) = i (y + 1)` with `r` real forces `|y| = 1` -/
theorem norm_eq_one_of_rel (r : ℝ) (y : ℂ) (h : (r : ℂ) * (y - 1) = Complex.I * (y + 1)) : ‖y‖ = 1 := by
  have hne : (r : ℂ) - Complex.I ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp at this
  have hy : y = ((r : ℂ) + Complex.I) / ((r : ℂ) - Complex.I) := by
    rw [eq_div_iff hne]
    linear_combination h
  rw [hy, norm_div]
  have h2 : ‖(r : ℂ) + Complex.I‖ = ‖(r : ℂ) - Complex.I‖ := by
    rw [Complex.norm_def, Complex.norm_def]
    congr 1
    simp [Complex.normSq_apply]
  rw [h2]
  exact div_self (norm_ne_zero_iff.mpr hne)

/-- `|y| = 1`, `y != 1`, `x (y - 1) = i (y + 1)` imply `x` real -/
theorem im_eq_zero_of_rel (x y : ℂ) (hy : ‖y‖ = 1) (h : x * (y - 1) = Complex.I * (y + 1)) : x.im = 0 := by
  have hy1 : y ≠ 1 := by
    intro h1
    rw [h1] at h
    have h3 : Complex.I * (1 + 1) = 0 := by rw [← h]; ring
    simp at h3
  have hne : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
  have hyne : y ≠ 0 := by
    intro h0; rw [h0] at hy; simp at hy
  have hconj : (starRingEnd ℂ) y = y⁻¹ := by
    rw [Complex.inv_def]
    have : Complex.normSq y = 1 := by
      rw [Complex.normSq_eq_norm_sq, hy]; norm_num
    rw [this]; simp
  have h' := congrArg (starRingEnd ℂ) h
  simp only [map_mul, map_sub, map_add, map_one, Complex.conj_I, hconj] at h'
  have e : (starRingEnd ℂ) x * (y - 1) = -((starRingEnd ℂ) x * (y⁻¹ - 1)) * y := by
    field_simp
    ring
  have h'' : (starRingEnd ℂ) x * (y - 1) = Complex.I * (y + 1) := by
    rw [e, h']
    field_simp
    ring
  have hcx : (starRingEnd ℂ) x = x := by
    have := h''.trans h.symm
    exact mul_right_cancel₀ hne this
  exact Complex.conj_eq_iff_im.mp hcx

end Erdos634.Draft.Wk44H

#print axioms Erdos634.Draft.Wk44H.cot_rel
#print axioms Erdos634.Draft.Wk44H.norm_eq_one_of_rel
#print axioms Erdos634.Draft.Wk44H.im_eq_zero_of_rel
