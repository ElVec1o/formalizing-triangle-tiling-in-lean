import Erdos634.Draft.Wk61C

/-!
# Wk61D: DCG 19 Theorem 3, Case I fan: strict convexity of the `(k+2)`-gon `C` (atom T3-2b, part 4)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case I ("`C` is a convex polygon with `k + 2` vertices").
* `NN_lt_mid`: the edges `1..k` (top bases together with the next leg): every other vertex is strictly inside (`F_lt` for the vertices ahead, signs for the vertices behind, `G_lt` for the far end `Q`).
* `NN_lt`: all edges.   `conv_cross`: `0 < cross(c_{nxt i} - c_i, c_j - c_i)` for every vertex `j` other than the ends of edge `i`: the polygon `c_0 .. c_{k+1}` is strictly convex, counterclockwise in the picture.
-/

namespace Erdos634.Draft.Wk61

open Real FanDat

section
variable {k : ℕ} {γ l c : ℝ}

theorem NN_lt_mid (h : FanDat k γ l c) {m : ℕ} (hm : m + 1 ≤ k) {j : ℕ} (hj : j ≤ k + 1) (hji : j ≠ m + 1)
    (hjn : j ≠ m + 2) : NN γ (m + 1) (vx c l γ k j) (vy c l γ k j) < RR c l γ k (m + 1) := by
  have hr := h.rho_pos; have hb := h.bb_pos; have hl := h.hl; have hs := h.sin_g; have hc := h.hc
  have hrm : 0 < rho c l γ ^ m := pow_pos hr m
  have hR : RR c l γ k (m + 1) = rho c l γ ^ m * (l * Real.sin γ) := by simp only [RR, if_pos hm]
  rcases j with _ | n
  · simp only [vx, vy, NN, th_succ]
    rw [hR]
    have : 0 ≤ Real.sin ((m : ℝ) * γ) := h.sin_m_nonneg (by omega)
    have h2 : 0 < rho c l γ ^ m * (l * Real.sin γ) := by positivity
    nlinarith [mul_nonneg hb.le this]
  · by_cases hn : n + 1 ≤ k
    · simp only [vx, vy, NN, th_succ, if_pos hn]
      rw [NN_MM c l γ ((m : ℝ) * γ) n, hR]
      rcases lt_or_gt_of_ne (show n ≠ m by omega) with hlt | hgt
      · -- n < m
        obtain ⟨s, rfl⟩ : ∃ s, m = n + s + 1 := ⟨m - n - 1, by omega⟩
        have e1 : (n : ℝ) * γ - ((n + s + 1 : ℕ) : ℝ) * γ = -(((s + 1 : ℕ) : ℝ) * γ) := by push_cast; ring
        have e2 : ((n : ℝ) + 1) * γ - ((n + s + 1 : ℕ) : ℝ) * γ = -((s : ℝ) * γ) := by push_cast; ring
        rw [e1, e2, Real.sin_neg, Real.sin_neg]
        have a1 : 0 < Real.sin (((s + 1 : ℕ) : ℝ) * γ) := h.sin_m_pos (by omega) (by omega)
        have a2 : 0 ≤ Real.sin ((s : ℝ) * γ) := h.sin_m_nonneg (by omega)
        have : rho c l γ ^ n * (c * -Real.sin (((s + 1 : ℕ) : ℝ) * γ) + l * -Real.sin ((s : ℝ) * γ)) < 0 := by
          apply mul_neg_of_pos_of_neg (pow_pos hr n)
          nlinarith [mul_pos hc a1, mul_nonneg hl.le a2]
        have h2 : 0 < rho c l γ ^ (n + s + 1) * (l * Real.sin γ) := by positivity
        linarith
      · -- n >= m + 2
        obtain ⟨t, rfl⟩ : ∃ t, n = m + t := ⟨n - m, by omega⟩
        have ht2 : 2 ≤ t := by omega
        have hF := F_lt h (t := t) ht2 (by omega)
        unfold FF at hF
        have e1 : ((m + t : ℕ) : ℝ) * γ - (m : ℝ) * γ = (t : ℝ) * γ := by push_cast; ring
        have e2 : (((m + t : ℕ) : ℝ) + 1) * γ - (m : ℝ) * γ = ((t : ℝ) + 1) * γ := by push_cast; ring
        rw [e1, e2]
        have : rho c l γ ^ (m + t) * (c * Real.sin ((t : ℝ) * γ) + l * Real.sin (((t : ℝ) + 1) * γ)) =
            rho c l γ ^ m * (rho c l γ ^ t * (l * Real.sin (((t : ℝ) + 1) * γ) + c * Real.sin ((t : ℝ) * γ))) := by ring
        rw [this]
        exact mul_lt_mul_of_pos_left hF hrm |>.trans_eq (by ring)
    · -- n + 1 = k + 1 : the far end Q
      have hnk : n = k := by omega
      subst hnk
      simp only [vx, vy, NN, th_succ, if_neg hn]
      obtain ⟨t, rfl⟩ : ∃ t, n = m + 1 + t := ⟨n - m - 1, by omega⟩
      have ht1 : 1 ≤ t := by omega
      have hG := G_lt h (t := t) ht1 (by omega)
      unfold GG at hG
      have hsin : Real.sin ((m : ℝ) * γ) = Real.sin (((t : ℝ) + 1) * γ) := by
        have : ((m + 1 + t : ℕ) : ℝ) * γ = Real.pi := h.hγ
        have e : (m : ℝ) * γ = Real.pi - ((t : ℝ) + 1) * γ := by push_cast at this; linarith
        rw [e, Real.sin_pi_sub]
      rw [hR, hsin]
      have hrb : l = rho c l γ * bb c l γ := h.rho_b.symm
      have e3 : rho c l γ ^ (m + 1 + t) = rho c l γ ^ (m + 1) * rho c l γ ^ t := by rw [pow_add]
      have hlt := mul_lt_mul_of_pos_left hG (show 0 < rho c l γ ^ (m + 1) * bb c l γ by positivity)
      have e4 : rho c l γ ^ (m + 1) * bb c l γ * (rho c l γ ^ t * Real.sin (((t : ℝ) + 1) * γ)) =
          rho c l γ ^ (m + 1 + t) * bb c l γ * Real.sin (((t : ℝ) + 1) * γ) := by rw [e3]; ring
      have e5 : rho c l γ ^ m * (l * Real.sin γ) = rho c l γ ^ (m + 1) * bb c l γ * Real.sin γ := by
        rw [pow_succ]
        linear_combination (-(rho c l γ ^ m * Real.sin γ)) * h.rho_b
      rw [e5]
      nlinarith [hlt, e4]

theorem nxt_succ (h : FanDat k γ l c) {m : ℕ} (hm : m + 1 ≤ k) : nxt k (m + 1) = m + 2 := by
  unfold nxt; split_ifs <;> omega

theorem NN_lt (h : FanDat k γ l c) {i j : ℕ} (hi : i ≤ k + 1) (hj : j ≤ k + 1) (hji : j ≠ i) (hjn : j ≠ nxt k i) :
    NN γ i (vx c l γ k j) (vy c l γ k j) < RR c l γ k i := by
  rcases i with _ | m
  · have hn : nxt k 0 = 1 := by unfold nxt; split_ifs <;> omega
    rw [hn] at hjn
    exact NN_lt_leg h (by omega) hj
  · by_cases hm : m + 1 ≤ k
    · rw [nxt_succ h hm] at hjn
      exact NN_lt_mid h hm hj hji hjn
    · have hk1 : m = k := by omega
      subst hk1
      have hn : nxt m (m + 1) = 0 := by unfold nxt; simp
      rw [hn] at hjn
      exact NN_lt_base h (by omega) (by omega)

theorem conv_cross (h : FanDat k γ l c) {i j : ℕ} (hi : i ≤ k + 1) (hj : j ≤ k + 1) (hji : j ≠ i) (hjn : j ≠ nxt k i) :
    0 < (vx c l γ k (nxt k i) - vx c l γ k i) * (vy c l γ k j - vy c l γ k i) -
      (vy c l γ k (nxt k i) - vy c l γ k i) * (vx c l γ k j - vx c l γ k i) := by
  rw [edge_x h hi, edge_y h hi]
  have e2 := edge_line h hi
  have hlt := NN_lt h hi hj hji hjn
  have hL := LL_pos h hi
  unfold NN at e2 hlt
  have key : -LL c l γ k i * Real.cos (th γ i) * (vy c l γ k j - vy c l γ k i) -
      -LL c l γ k i * Real.sin (th γ i) * (vx c l γ k j - vx c l γ k i) =
      LL c l γ k i * (RR c l γ k i - (vy c l γ k j * Real.cos (th γ i) - vx c l γ k j * Real.sin (th γ i))) := by
    linear_combination (LL c l γ k i) * e2
  rw [key]
  exact mul_pos hL (sub_pos.2 hlt)

end

end Erdos634.Draft.Wk61
