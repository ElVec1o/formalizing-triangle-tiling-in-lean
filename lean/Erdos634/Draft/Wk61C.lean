import Erdos634.Draft.Wk61B

/-!
# Wk61C: DCG 19 Theorem 3, Case I fan: edge lines, positivity and the strict inequalities for the leg edge and the base edge (atom T3-2b, part 3)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case I.
* `NN_MM`: `NN` of the vertex `(MX n, MY n)` is `rho^n (c sin((n-m) gamma) + l sin((n-m+1) gamma))` for the line of index `theta = m gamma`.
* `edge_line` (E2): the start vertex of edge `i` lies on its line; `LL_pos`, `RR_pos`.
* `NN_lt_leg`: edge `0` (the leg `[P_2, o_1]`, `theta = -gamma`): every vertex `j >= 2` is strictly inside (`F_lt`).
* `NN_lt_base`: edge `k+1` (the base `[Q, P_2]`, `theta = pi`): every vertex `1 <= j <= k` has `y > 0`.
-/

namespace Erdos634.Draft.Wk61

open Real FanDat

section
variable {k : ℕ} {γ l c : ℝ}

theorem NN_MM (c l γ θ : ℝ) (n : ℕ) :
    MY c l γ n * Real.cos θ - MX c l γ n * Real.sin θ =
      rho c l γ ^ n * (c * Real.sin ((n : ℝ) * γ - θ) + l * Real.sin (((n : ℝ) + 1) * γ - θ)) := by
  unfold MX MY; rw [Real.sin_sub, Real.sin_sub]; ring

theorem th_zero (γ : ℝ) : th γ 0 = -γ := by unfold th; simp

theorem th_succ (γ : ℝ) (m : ℕ) : th γ (m + 1) = (m : ℝ) * γ := by unfold th; push_cast; ring

theorem edge_line (h : FanDat k γ l c) {i : ℕ} (hi : i ≤ k + 1) :
    NN γ i (vx c l γ k i) (vy c l γ k i) = RR c l γ k i := by
  rcases i with _ | m
  · simp only [vx, vy, RR, NN, th_zero, Real.cos_neg, Real.sin_neg]; ring
  · by_cases hm : m + 1 ≤ k
    · simp only [vx, vy, RR, NN, th_succ, if_pos hm]
      have := NN_MM c l γ ((m : ℝ) * γ) m
      have e : (m : ℝ) * γ - (m : ℝ) * γ = 0 := by ring
      have e2 : ((m : ℝ) + 1) * γ - (m : ℝ) * γ = γ := by ring
      rw [e, e2] at this
      rw [this]; simp
    · have hk1 : m = k := by omega
      subst hk1
      simp only [vx, vy, RR, NN, th_succ, if_neg hm]
      rw [h.hγ, Real.sin_pi]; simp

theorem LL_pos (h : FanDat k γ l c) {i : ℕ} (hi : i ≤ k + 1) : 0 < LL c l γ k i := by
  have hr := h.rho_pos; have hb := h.bb_pos; have := h.hl; have := h.hc
  rcases i with _ | m
  · simp only [LL]; exact h.hl
  · simp only [LL]
    split_ifs
    · positivity
    · positivity
    · positivity

theorem RR_pos (h : FanDat k γ l c) {i : ℕ} (hi : i ≤ k) : 0 < RR c l γ k i := by
  have hr := h.rho_pos; have hb := h.bb_pos; have := h.hl; have := h.sin_g
  rcases i with _ | m
  · simp only [RR]; positivity
  · simp only [RR, if_pos hi]; positivity

/-- the leg edge `i = 0`: all vertices `j >= 2` are strictly inside -/
theorem NN_lt_leg (h : FanDat k γ l c) {j : ℕ} (hj2 : 2 ≤ j) (hjk : j ≤ k + 1) :
    NN γ 0 (vx c l γ k j) (vy c l γ k j) < RR c l γ k 0 := by
  have hr := h.rho_pos; have hb := h.bb_pos; have := h.hl; have := h.sin_g
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  by_cases hnk : n + 1 ≤ k
  · have hF := F_lt h (t := n + 1) (by omega) (by omega)
    simp only [vx, vy, RR, NN, th_zero, if_pos hnk]
    have e := NN_MM c l γ (-γ) n
    have e1 : (n : ℝ) * γ - -γ = ((n : ℝ) + 1) * γ := by ring
    have e2 : ((n : ℝ) + 1) * γ - -γ = ((n : ℝ) + 1 + 1) * γ := by ring
    rw [e1, e2] at e
    rw [e]
    unfold FF at hF
    have hrb := h.rho_b
    have key : rho c l γ * (rho c l γ ^ n * (c * Real.sin (((n : ℝ) + 1) * γ) + l * Real.sin (((n : ℝ) + 1 + 1) * γ))) =
        rho c l γ ^ (n + 1) * (c * Real.sin (((n : ℝ) + 1) * γ) + l * Real.sin (((n : ℝ) + 1 + 1) * γ)) := by ring
    -- hF : rho^(n+1) * (l sin((n+1+1) gamma) + c sin((n+1) gamma)) < l sin gamma
    push_cast at hF
    have hlt : rho c l γ * (rho c l γ ^ n * (c * Real.sin (((n : ℝ) + 1) * γ) + l * Real.sin (((n : ℝ) + 1 + 1) * γ))) <
        rho c l γ * (bb c l γ * Real.sin γ) := by
      rw [key]; nlinarith [hF, hrb]
    exact lt_of_mul_lt_mul_left hlt hr.le
  · have hk1 : n = k := by omega
    subst hk1
    simp only [vx, vy, RR, NN, th_zero, if_neg hnk, Real.cos_neg, Real.sin_neg]
    have : 0 < rho c l γ ^ n * bb c l γ * Real.sin γ := by positivity
    nlinarith [mul_pos hb h.sin_g, this]

/-- the base edge `i = k + 1`: `y > 0` at the vertices `1 <= j <= k` -/
theorem NN_lt_base (h : FanDat k γ l c) {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    NN γ (k + 1) (vx c l γ k j) (vy c l γ k j) < RR c l γ k (k + 1) := by
  have hr := h.rho_pos
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  simp only [vx, vy, RR, NN, if_pos hjk, if_neg (show ¬ (k + 1 ≤ k) by omega)]
  have e : th γ (k + 1) = (k : ℝ) * γ := th_succ γ k
  rw [e, h.hγ, Real.cos_pi, Real.sin_pi]
  unfold MY
  have : 0 < rho c l γ ^ n * (c * Real.sin ((n : ℝ) * γ) + l * Real.sin (((n : ℝ) + 1) * γ)) := by
    apply mul_pos (pow_pos hr n)
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · simp; exact mul_pos h.hl h.sin_g
    · have a1 : 0 ≤ Real.sin (((n : ℝ) + 1) * γ) := by
        have := h.sin_m_nonneg (m := n + 1) (by omega)
        simpa using this
      have a2 : 0 < Real.sin ((n : ℝ) * γ) := h.sin_m_pos hp (by omega)
      nlinarith [mul_nonneg h.hl.le a1, mul_pos h.hc a2]
  unfold MY at this
  nlinarith

end

end Erdos634.Draft.Wk61
