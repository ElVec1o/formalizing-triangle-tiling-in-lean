import Erdos634.Draft.Wk61F

/-!
# Wk61G: DCG 19 Theorem 3, Case I fan: the sector argument and the separation of the trapezoids (atom T3-2b, part 7, pure real)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case I.
* `carrier_inTrap`: a point of the half-plane polygon `{NN i <= RR i, i <= k+1}` lies in some `T_{m+1}`, `m + 1 <= k` (the largest `m` with `NN (m+1) >= 0`).
* `inTrap_sep1`, `inTrap_sep2`: on `T_{m+1}` one has `NN (m+2) <= 0`; on `T_{n+1}`, `m < n`, one has `NN (m+2) >= 0` (the sector rays separate the trapezoids).
-/

namespace Erdos634.Draft.Wk61

open scoped Classical
open Erdos634.Draft.Wk38 (trapCoords cotR)
open Real FanDat

section
variable {k : ℕ} {γ l c : ℝ}

theorem RR_last (c l γ : ℝ) (k : ℕ) : RR c l γ k (k + 1) = 0 := by simp [RR]

theorem inTrap_iff (c l γ : ℝ) (m : ℕ) (x y : ℝ) : InTrap c l γ m x y ↔
    0 ≤ Real.cos ((m : ℝ) * γ) * y - Real.sin ((m : ℝ) * γ) * x ∧
    Real.cos ((m : ℝ) * γ) * y - Real.sin ((m : ℝ) * γ) * x ≤ rho c l γ ^ m * (l * Real.sin γ) ∧
    (Real.cos ((m : ℝ) * γ) * y - Real.sin ((m : ℝ) * γ) * x) * cotR γ ≤ Real.cos ((m : ℝ) * γ) * x + Real.sin ((m : ℝ) * γ) * y ∧
    Real.cos ((m : ℝ) * γ) * x + Real.sin ((m : ℝ) * γ) * y ≤ rho c l γ ^ m * bb c l γ -
      (Real.cos ((m : ℝ) * γ) * y - Real.sin ((m : ℝ) * γ) * x) * cotR γ := by
  unfold InTrap trapCoords
  simp only [Set.mem_setOf_eq]

theorem cot_le_iff (h : FanDat k γ l c) (a b : ℝ) : a * cotR γ ≤ b ↔ a * Real.cos γ ≤ b * Real.sin γ := by
  have hs := h.sin_g
  unfold cotR
  rw [← mul_div_assoc, div_le_iff₀ hs]

theorem carrier_inTrap (h : FanDat k γ l c) {x y : ℝ} (hcar : ∀ i : ℕ, i ≤ k + 1 → NN γ i x y ≤ RR c l γ k i) :
    ∃ m : ℕ, m + 1 ≤ k ∧ InTrap c l γ m x y := by
  have hr := h.rho_pos; have hb := h.bb_pos; have hl := h.hl; have hs := h.sin_g
  have hk3 := h.hk
  have hy : 0 ≤ y := by
    have h1 := hcar (k + 1) le_rfl
    rw [NN_succ_eq, RR_last, h.hγ, Real.cos_pi, Real.sin_pi] at h1
    linarith
  set P : ℕ → Prop := fun m => 0 ≤ NN γ (m + 1) x y with hP
  have hP0 : P 0 := by
    show 0 ≤ NN γ (0 + 1) x y
    rw [NN_succ_eq]; simpa using hy
  set m := Nat.findGreatest P (k - 1) with hm
  have hPm : P m := Nat.findGreatest_spec (P := P) (Nat.zero_le _) hP0
  have hle : m ≤ k - 1 := Nat.findGreatest_le _
  have hmk : m + 1 ≤ k := by omega
  have hnext : NN γ (m + 2) x y ≤ 0 := by
    by_cases hlast : m = k - 1
    · have : m + 2 = k + 1 := by omega
      have h1 := hcar (m + 2) (by omega)
      rw [this, RR_last] at h1
      rw [this]; exact h1
    · have hlt : m < k - 1 := by omega
      have hnot : ¬ P (m + 1) := Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self m) (by omega)
      have : NN γ (m + 1 + 1) x y < 0 := by
        by_contra hcon
        exact hnot (not_lt.mp hcon)
      exact this.le
  refine ⟨m, hmk, ?_⟩
  rw [inTrap_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 : 0 ≤ NN γ (m + 1) x y := hPm
    rwa [NN_succ_eq] at h0
  · have h1 := hcar (m + 1) (by omega)
    have hR : RR c l γ k (m + 1) = rho c l γ ^ m * (l * Real.sin γ) := by simp only [RR, if_pos hmk]
    rw [NN_succ_eq, hR] at h1
    exact h1
  · rw [cot_le_iff h]
    rw [NN_succ2_eq] at hnext
    linarith
  · have hq : (Real.cos ((m : ℝ) * γ) * y - Real.sin ((m : ℝ) * γ) * x) * cotR γ ≤
        rho c l γ ^ m * bb c l γ - (Real.cos ((m : ℝ) * γ) * x + Real.sin ((m : ℝ) * γ) * y) := by
      rw [cot_le_iff h]
      have h1 := hcar m (by omega)
      rw [NN_pred_eq] at h1
      have hR : RR c l γ k m = rho c l γ ^ m * bb c l γ * Real.sin γ := by
        rcases m with _ | m'
        · simp [RR, bb]
        · have hm' : m' + 1 ≤ k := by omega
          simp only [RR, if_pos hm']
          rw [pow_succ]
          linear_combination (-(rho c l γ ^ m' * Real.sin γ)) * h.rho_b
      rw [hR] at h1
      nlinarith
    linarith

theorem inTrap_sep1 (h : FanDat k γ l c) {m : ℕ} {x y : ℝ} (hT : InTrap c l γ m x y) : NN γ (m + 2) x y ≤ 0 := by
  rw [inTrap_iff] at hT
  obtain ⟨_, _, h3, _⟩ := hT
  rw [cot_le_iff h] at h3
  rw [NN_succ2_eq]
  linarith

theorem inTrap_sep2 (h : FanDat k γ l c) {m n : ℕ} (hmn : m < n) (hn : n + 1 ≤ k) {x y : ℝ} (hT : InTrap c l γ n x y) :
    0 ≤ NN γ (m + 2) x y := by
  have hs := h.sin_g
  rw [inTrap_iff] at hT
  obtain ⟨a0, _, a3, _⟩ := hT
  rw [cot_le_iff h] at a3
  obtain ⟨t, rfl⟩ : ∃ t, n = m + 1 + t := ⟨n - m - 1, by omega⟩
  rw [NN_rot γ (m + 2) (((m + 1 + t : ℕ) : ℝ) * γ) x y]
  have e : (((m + 1 + t : ℕ) : ℝ) * γ) - th γ (m + 2) = (t : ℝ) * γ := by unfold th; push_cast; ring
  rw [e]
  have b1 : 0 ≤ Real.sin ((t : ℝ) * γ) := h.sin_m_nonneg (by omega)
  have b2 : 0 ≤ Real.sin (((t : ℝ) + 1) * γ) := by
    have := h.sin_m_nonneg (m := t + 1) (by omega)
    simpa using this
  set q1 := Real.cos (((m + 1 + t : ℕ) : ℝ) * γ) * x + Real.sin (((m + 1 + t : ℕ) : ℝ) * γ) * y
  set q2 := Real.cos (((m + 1 + t : ℕ) : ℝ) * γ) * y - Real.sin (((m + 1 + t : ℕ) : ℝ) * γ) * x
  have hsum : Real.sin (((t : ℝ) + 1) * γ) = Real.sin ((t : ℝ) * γ) * Real.cos γ + Real.cos ((t : ℝ) * γ) * Real.sin γ := by
    rw [add_mul, one_mul, Real.sin_add]
  have key : Real.sin γ * (q1 * Real.sin ((t : ℝ) * γ) + q2 * Real.cos ((t : ℝ) * γ)) ≥
      q2 * Real.sin (((t : ℝ) + 1) * γ) := by
    rw [hsum]
    nlinarith [mul_nonneg b1 (sub_nonneg.2 a3), mul_comm q1 (Real.sin ((t : ℝ) * γ))]
  have : 0 ≤ q2 * Real.sin (((t : ℝ) + 1) * γ) := mul_nonneg a0 b2
  have h5 : 0 ≤ Real.sin γ * (q1 * Real.sin ((t : ℝ) * γ) + q2 * Real.cos ((t : ℝ) * γ)) := by linarith
  exact nonneg_of_mul_nonneg_right h5 hs

end

end Erdos634.Draft.Wk61
