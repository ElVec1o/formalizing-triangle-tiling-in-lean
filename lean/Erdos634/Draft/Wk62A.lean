import Erdos634.Draft.Wk61K

/-!
# Wk62A: DCG 19 Theorem 3, Case I: scaling of the fan data and the vertex facts needed for the placement (atom T3-3b, part 1)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case I ("a small trapezoid").
* `scaleFD`: `FanDat k gamma l c` gives `FanDat k gamma (s l) (s c)` (the print's "suitable homothetic transformation" / "sufficiently small").
* `vx_scale`, `vy_scale`: the vertices of the fan scale linearly (`rho` is scale free, `b` scales).
* `MY_pos`: `y > 0` at the vertices `1 <= i <= k`; `vx_zero`, `vx_last`, `vy_zero`, `vy_last`: the two vertices on the base line `P_2 = (b, 0)`, `Q = (-rho^k b, 0)`.
* `BB`: `sum_{i <= k+1} (|x_i| + |y_i|)`, `vert_le`, `BB_scale`, `b_le_BB`, `rhob_le_BB`.
-/

namespace Erdos634.Draft.Wk62

open Erdos634.Draft.Wk61 Real FanDat

section
variable {k : ℕ} {γ l c : ℝ}

theorem scaleFD (h : FanDat k γ l c) {s : ℝ} (hs : 0 < s) : FanDat k γ (s * l) (s * c) :=
  ⟨h.hk, h.hγ, mul_pos hs h.hl, mul_pos hs h.hc⟩

theorem bb_scale (c l γ s : ℝ) : bb (s * c) (s * l) γ = s * bb c l γ := by unfold bb; ring

theorem rho_scale (c l γ : ℝ) {s : ℝ} (hs : 0 < s) : rho (s * c) (s * l) γ = rho c l γ := by
  unfold rho; rw [bb_scale]; exact mul_div_mul_left l _ hs.ne'

theorem MX_scale (c l γ : ℝ) {s : ℝ} (hs : 0 < s) (m : ℕ) : MX (s * c) (s * l) γ m = s * MX c l γ m := by
  unfold MX; rw [rho_scale c l γ hs]; ring

theorem MY_scale (c l γ : ℝ) {s : ℝ} (hs : 0 < s) (m : ℕ) : MY (s * c) (s * l) γ m = s * MY c l γ m := by
  unfold MY; rw [rho_scale c l γ hs]; ring

theorem vx_scale (c l γ : ℝ) {s : ℝ} (hs : 0 < s) (k i : ℕ) : vx (s * c) (s * l) γ k i = s * vx c l γ k i := by
  rcases i with _ | m
  · simp only [vx]; exact bb_scale c l γ s
  · simp only [vx]
    split_ifs
    · exact MX_scale c l γ hs m
    · rw [rho_scale c l γ hs, bb_scale]; ring

theorem vy_scale (c l γ : ℝ) {s : ℝ} (hs : 0 < s) (k i : ℕ) : vy (s * c) (s * l) γ k i = s * vy c l γ k i := by
  rcases i with _ | m
  · simp only [vy]; ring
  · simp only [vy]
    split_ifs
    · exact MY_scale c l γ hs m
    · ring

theorem vx_zero (c l γ : ℝ) (k : ℕ) : vx c l γ k 0 = bb c l γ := rfl
theorem vy_zero (c l γ : ℝ) (k : ℕ) : vy c l γ k 0 = 0 := rfl
theorem vx_last (c l γ : ℝ) (k : ℕ) : vx c l γ k (k + 1) = -(rho c l γ ^ k * bb c l γ) := by
  simp only [vx]; rw [if_neg (by omega)]
theorem vy_last (c l γ : ℝ) (k : ℕ) : vy c l γ k (k + 1) = 0 := by
  simp only [vy]; rw [if_neg (by omega)]

theorem MY_pos (h : FanDat k γ l c) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) : 0 < vy c l γ k i := by
  have hr := h.rho_pos
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  simp only [vy, if_pos hik]
  unfold MY
  apply mul_pos (pow_pos hr n)
  rcases Nat.eq_zero_or_pos n with rfl | hp
  · simp; exact mul_pos h.hl h.sin_g
  · have a1 : 0 ≤ Real.sin (((n : ℝ) + 1) * γ) := by
      have := h.sin_m_nonneg (m := n + 1) (by omega)
      simpa using this
    have a2 : 0 < Real.sin ((n : ℝ) * γ) := h.sin_m_pos hp (by omega)
    nlinarith [mul_nonneg h.hl.le a1, mul_pos h.hc a2]

theorem rhob_pos (h : FanDat k γ l c) : 0 < rho c l γ ^ k * bb c l γ :=
  mul_pos (pow_pos h.rho_pos k) h.bb_pos

/-- sum of `|x_i| + |y_i|` over the `k + 2` vertices -/
noncomputable def BB (c l γ : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 2), (|vx c l γ k i| + |vy c l γ k i|)

theorem vert_le (c l γ : ℝ) (k : ℕ) {i : ℕ} (hi : i ≤ k + 1) : |vx c l γ k i| + |vy c l γ k i| ≤ BB c l γ k :=
  Finset.single_le_sum (f := fun i => |vx c l γ k i| + |vy c l γ k i|) (fun i _ => by positivity)
    (Finset.mem_range.mpr (by omega))

theorem BB_scale (c l γ : ℝ) {s : ℝ} (hs : 0 < s) (k : ℕ) : BB (s * c) (s * l) γ k = s * BB c l γ k := by
  unfold BB
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [vx_scale c l γ hs, vy_scale c l γ hs, abs_mul, abs_mul, abs_of_pos hs]; ring

theorem BB_nonneg (c l γ : ℝ) (k : ℕ) : 0 ≤ BB c l γ k := by
  unfold BB; exact Finset.sum_nonneg (fun i _ => by positivity)

theorem b_le_BB (h : FanDat k γ l c) : bb c l γ ≤ BB c l γ k := by
  have := vert_le c l γ k (i := 0) (by omega)
  rw [vx_zero, vy_zero, abs_of_pos h.bb_pos] at this
  simpa using this

theorem rhob_le_BB (h : FanDat k γ l c) : rho c l γ ^ k * bb c l γ ≤ BB c l γ k := by
  have := vert_le c l γ k (i := k + 1) le_rfl
  rw [vx_last, vy_last, abs_neg, abs_of_pos (rhob_pos h)] at this
  simpa using this

end

end Erdos634.Draft.Wk62
