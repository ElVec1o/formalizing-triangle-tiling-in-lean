import Mathlib

/-!
# Wk60A: DCG 19 Theorem 3, proof step "k_j >= 4, gamma < pi/2" and "k_i >= 0" (pure real arithmetic)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.
Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3.
Print: "Since 0 < gamma < pi and gamma != pi/2, pi/3, 2pi/3, this implies k_j >= 4 and gamma < pi/2" (`k_ge_four`),
and "suppose k_i < 0 ... this would imply p_i - r_i = 3 and z_i = 2, that is delta = 2pi/3, gamma = pi/3, which is impossible" (`no_neg_angle`).
-/

namespace Erdos634.Draft.Wk60

open Real

/-- `k * gamma = w * pi` with `w in {1,2}`, `k >= 1`, gamma not in {pi/2, pi/3, 2pi/3}: `k >= 4` and `gamma < pi/2`. -/
theorem k_ge_four {γ : ℝ} {k w : ℕ} (h0 : 0 < γ) (h1 : γ < π) (h2 : γ ≠ π / 2) (h3 : γ ≠ π / 3)
    (h4 : γ ≠ 2 * π / 3) (hk : 1 ≤ k) (hw : w = 1 ∨ w = 2) (h : (k : ℝ) * γ = w * π) :
    4 ≤ k ∧ γ < π / 2 := by
  have hpi := Real.pi_pos
  have hk4 : 4 ≤ k := by
    by_contra hlt
    push_neg at hlt
    interval_cases k <;> rcases hw with rfl | rfl <;> norm_num at h
    · linarith
    · linarith
    · exact h2 (by linarith)
    · linarith
    · exact h3 (by linarith)
    · exact h4 (by linarith)
  refine ⟨hk4, ?_⟩
  by_contra hge
  push_neg at hge
  have hk4' : (4 : ℝ) ≤ k := by exact_mod_cast hk4
  rcases hge.eq_or_lt with heq | hlt
  · exact h2 heq.symm
  · have hw2 : (w : ℝ) ≤ 2 := by rcases hw with rfl | rfl <;> norm_num
    nlinarith

/-- `m * (pi - gamma) = z * pi`, `z in {1,2}`, `m >= 1`, `gamma < pi/2` (so `delta > pi/2`), `gamma != pi/3`: impossible. -/
theorem no_neg_angle {γ : ℝ} {m z : ℕ} (h0 : 0 < γ) (hlt : γ < π / 2) (h3 : γ ≠ π / 3) (hm : 1 ≤ m)
    (hz : z = 1 ∨ z = 2) (h : (m : ℝ) * (π - γ) = z * π) : False := by
  have hpi := Real.pi_pos
  have hm4 : m < 4 := by
    by_contra hge
    push_neg at hge
    have hm4' : (4 : ℝ) ≤ m := by exact_mod_cast hge
    have hz2 : (z : ℝ) ≤ 2 := by rcases hz with rfl | rfl <;> norm_num
    nlinarith
  interval_cases m <;> rcases hz with rfl | rfl <;> norm_num at h
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · exact h3 (by linarith)

/-- negative control: `gamma = pi/2` really is excluded (`k = 2, w = 1` satisfies the equation but not `4 <= k`). -/
theorem k_ge_four_needs_exclusion : ∃ γ : ℝ, 0 < γ ∧ γ < π ∧ ¬ (4 ≤ 2 ∧ γ < π / 2) ∧
    ((2 : ℕ) : ℝ) * γ = ((1 : ℕ) : ℝ) * π := by
  refine ⟨π / 2, by positivity, by linarith [Real.pi_pos], by norm_num, by push_cast; ring⟩

end Erdos634.Draft.Wk60
