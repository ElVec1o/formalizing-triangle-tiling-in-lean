import Mathlib

/-!
# Wk54A: Laczkovich, Combinatorica 10 (1990), Theorem 21, step (b): classification of the polygon-vertex equations (2026-11-26)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 21, p. 294-295).

Printed: "Since `3 gamma >= 2 gamma + beta >= 2 gamma + alpha >= alpha + beta + gamma = pi` and `gamma + 2 beta >= gamma + beta + alpha = pi`, each of the equations (10) must take the form
`2 gamma = delta_i`, `beta + gamma = delta_i`, `k alpha + gamma = delta_i (k >= 0)` or `k alpha + m beta = delta_i (k, m >= 0)`.  If any of `2 gamma, beta + gamma, gamma, alpha + gamma, alpha, beta, alpha + beta` occurs then (i);
therefore each is of the form (13) `k alpha + gamma = delta (k >= 2)` or (14) `k alpha + m beta = delta (max (k, m) >= 2)`."
`classify` is exactly this: for natural `a, b, c` with `0 < a alpha + b beta + c gamma < pi` the value is in the list of (i), or `(c, b, a)` is of the form (13), or `c = 0` and `max a b >= 2`.
Witness `classify_wit_13`: `(a,b,c) = (2,0,1)` for the triangle `(pi/10, pi/3, 17 pi/30)` is a (13) case (value `23 pi / 30`, not in the list).  Negative control `classify_ctl`: the case (a,b,c) = (0,0,2) lands in the list.
-/

namespace Erdos634.Draft.Wk54A

open Real

/-- the list of (i): `delta in {alpha, beta, gamma, pi - alpha, pi - beta, pi - gamma, 2 gamma}` -/
def InList21 (α β γ δ : ℝ) : Prop :=
  δ = α ∨ δ = β ∨ δ = γ ∨ δ = π - α ∨ δ = π - β ∨ δ = π - γ ∨ δ = 2 * γ

theorem classify (α β γ : ℝ) (hα : 0 < α) (hαβ : α ≤ β) (hβγ : β ≤ γ) (hs : α + β + γ = π)
    (a b c : ℕ) (hpos : 0 < (a : ℝ) * α + b * β + c * γ) (hlt : (a : ℝ) * α + b * β + c * γ < π) :
    InList21 α β γ ((a : ℝ) * α + b * β + c * γ) ∨ (c = 1 ∧ b = 0 ∧ 2 ≤ a) ∨ (c = 0 ∧ 2 ≤ max a b) := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hγ : 0 < γ := lt_of_lt_of_le hβ hβγ
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have haα := mul_nonneg ha0 hα.le
  have hbβ := mul_nonneg hb0 hβ.le
  rcases Nat.lt_or_ge c 3 with hc | hc
  swap
  · exfalso
    have h3 : (3 : ℝ) ≤ c := by exact_mod_cast hc
    nlinarith [mul_le_mul_of_nonneg_right h3 hγ.le]
  obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  · -- c = 0
    by_cases h1 : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := h1; simp at hpos
    by_cases h2 : a = 1 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := h2; left; unfold InList21; norm_num
    by_cases h3 : a = 0 ∧ b = 1
    · obtain ⟨rfl, rfl⟩ := h3; left; unfold InList21; norm_num
    by_cases h4 : a = 1 ∧ b = 1
    · obtain ⟨rfl, rfl⟩ := h4
      left; unfold InList21
      right; right; right; right; right; left
      push_cast; linarith
    right; right; exact ⟨rfl, by omega⟩
  · -- c = 1
    push_cast at hpos hlt
    by_cases hb2 : 2 ≤ b
    · exfalso
      have : (2 : ℝ) ≤ b := by exact_mod_cast hb2
      nlinarith [mul_le_mul_of_nonneg_right this hβ.le]
    have hb : b = 0 ∨ b = 1 := by omega
    rcases hb with rfl | rfl
    · by_cases ha2 : 2 ≤ a
      · right; left; exact ⟨rfl, rfl, ha2⟩
      · left
        have : a = 0 ∨ a = 1 := by omega
        rcases this with rfl | rfl
        · unfold InList21; right; right; left; push_cast; ring
        · unfold InList21; right; right; right; right; left; push_cast; linarith
    · by_cases ha1 : 1 ≤ a
      · exfalso
        have : (1 : ℝ) ≤ a := by exact_mod_cast ha1
        push_cast at hlt
        nlinarith [mul_le_mul_of_nonneg_right this hα.le]
      · have : a = 0 := by omega
        subst this
        left; unfold InList21; right; right; right; left; push_cast; linarith
  · -- c = 2
    push_cast at hpos hlt
    by_cases h1 : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := h1; left; unfold InList21; right; right; right; right; right; right; push_cast; ring
    exfalso
    by_cases ha1 : 1 ≤ a
    · have : (1 : ℝ) ≤ a := by exact_mod_cast ha1
      nlinarith [mul_le_mul_of_nonneg_right this hα.le]
    · have hb1 : 1 ≤ b := by omega
      have : (1 : ℝ) ≤ b := by exact_mod_cast hb1
      nlinarith [mul_le_mul_of_nonneg_right this hβ.le]

/-- witness: the triangle `(pi/10, pi/3, 17 pi/30)` and `(a, b, c) = (2, 0, 1)`: a case (13); value `23 pi / 30` is not in the list (the triangle `(pi/6, pi/3, pi/2)` would give `5 pi/6 = pi - alpha`, in the list) -/
theorem classify_wit_13 :
    (0 : ℝ) < π / 10 ∧ π / 10 ≤ π / 3 ∧ π / 3 ≤ 17 * π / 30 ∧ π / 10 + π / 3 + 17 * π / 30 = π ∧
    ¬ InList21 (π / 10) (π / 3) (17 * π / 30) (((2 : ℕ) : ℝ) * (π / 10) + ((0 : ℕ) : ℝ) * (π / 3) + ((1 : ℕ) : ℝ) * (17 * π / 30)) ∧
    ((1 : ℕ) = 1 ∧ (0 : ℕ) = 0 ∧ 2 ≤ (2 : ℕ)) := by
  have hp := Real.pi_pos
  refine ⟨by positivity, by linarith, by linarith, by ring, ?_, ⟨rfl, rfl, le_rfl⟩⟩
  unfold InList21
  push_cast
  rintro (h | h | h | h | h | h | h) <;> linarith

/-- negative control: `(0,0,2)` gives `2 gamma`, in the list (so the (13)/(14) alternatives are not forced there) -/
theorem classify_ctl (α β γ : ℝ) : InList21 α β γ (((0 : ℕ) : ℝ) * α + ((0 : ℕ) : ℝ) * β + ((2 : ℕ) : ℝ) * γ) := by
  unfold InList21; right; right; right; right; right; right; push_cast; ring

end Erdos634.Draft.Wk54A

#print axioms Erdos634.Draft.Wk54A.classify
#print axioms Erdos634.Draft.Wk54A.classify_wit_13
