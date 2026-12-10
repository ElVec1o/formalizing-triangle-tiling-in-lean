import Erdos634.Draft.Wk104F

/-!
# Wk104H: for `n >= 19` NO chain of this kind closes, whatever the shapes, 2026-12-01

NOTE, UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Theorem 2, p. 414: "For `n >= 9` we need a more complicated construction
involving a longer chain of similar symmetric trapezoids. We omit the details."

The recursion is LINEAR in the short bases `y_i`:  `v_{i+1} = M v_i + y_i (1,0,1)` with `v_0 = (1,0,1)`, so
`a_m = g_m + Σ_{j<m} y_j g_{m-1-j}`  (`chain_linear`).
If `27/32 <= c³`, `c < 1` (true at `c = cos (2π/n)` for every `n >= 19`) all `g_m` are positive, so `a_{K+1} > 0`: there is NO closing chain with
nonnegative short bases, similar or not (`no_chain`).  This concerns exactly this chain (each new trapezoid in the notch, its leg along the whole out-edge,
all `n` rotated copies).  It does NOT show that `R_n` has no decomposition into similar symmetric trapezoids.
-/

namespace Erdos634.Draft.Wk104

/-- the recursion in terms of the short bases `y` -/
def sty (c : ℝ) (y : ℕ → ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (1, 0, 1)
  | i + 1 => (y i + 2 * c * (sty c y i).1 - (sty c y i).2.2, (sty c y i).1, (sty c y i).2.1 + y i)

/-- the greedy orbit -/
noncomputable def G (c : ℝ) (m : ℕ) : ℝ × ℝ × ℝ := sty c (fun _ => 0) m

theorem G_zero (c : ℝ) : G c 0 = (1, 0, 1) := rfl

theorem G_succ (c : ℝ) (m : ℕ) : G c (m + 1) = (2 * c * (G c m).1 - (G c m).2.2, (G c m).1, (G c m).2.1) := by
  unfold G
  simp only [sty, zero_add, add_zero]

theorem gq_eq (c : ℝ) (m : ℕ) : gq c m = (G c m).1 := by
  have : st c (fun _ => 0) m = G c m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [st, ih, G_succ, zero_mul, zero_add, add_zero]
  unfold gq; rw [this]

/-- superposition -/
theorem chain_linear (c : ℝ) (y : ℕ → ℝ) (m : ℕ) :
    (sty c y m).1 = (G c m).1 + ∑ j ∈ Finset.range m, y j * (G c (m - 1 - j)).1 ∧
    (sty c y m).2.1 = (G c m).2.1 + ∑ j ∈ Finset.range m, y j * (G c (m - 1 - j)).2.1 ∧
    (sty c y m).2.2 = (G c m).2.2 + ∑ j ∈ Finset.range m, y j * (G c (m - 1 - j)).2.2 := by
  induction m with
  | zero => simp [sty, G]
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have shift : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range (m + 1), y j * f (m + 1 - 1 - j)
        = (∑ j ∈ Finset.range m, y j * f (m - 1 - j + 1)) + y m * f 0 := by
      intro f
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl (fun j hj => ?_)
        have : j < m := Finset.mem_range.mp hj
        rw [show m + 1 - 1 - j = m - 1 - j + 1 by omega]
      · rw [show m + 1 - 1 - m = 0 by omega]
    refine ⟨?_, ?_, ?_⟩
    · rw [shift (fun k => (G c k).1), G_zero, G_succ]
      simp only [sty, G_succ, mul_one]
      rw [h1, h3]
      have : ∑ j ∈ Finset.range m, y j * (2 * c * (G c (m - 1 - j)).1 - (G c (m - 1 - j)).2.2)
          = 2 * c * (∑ j ∈ Finset.range m, y j * (G c (m - 1 - j)).1) - ∑ j ∈ Finset.range m, y j * (G c (m - 1 - j)).2.2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [this]; ring
    · rw [shift (fun k => (G c k).2.1), G_zero, G_succ]
      simp only [sty, G_succ, mul_zero, add_zero]
      rw [h1]
    · rw [shift (fun k => (G c k).2.2), G_zero, G_succ]
      simp only [sty, G_succ, mul_one]
      rw [h2]; ring

/-- the third component is the first, two steps back -/
theorem G_rec (c : ℝ) (i : ℕ) : (G c (i + 3)).1 = 2 * c * (G c (i + 2)).1 - (G c i).1 := by
  rw [G_succ c (i + 2)]
  have : (G c (i + 2)).2.2 = (G c i).1 := by
    rw [G_succ c (i + 1)]
    simp only
    rw [G_succ c i]
  simp only [this]

/-- all `g_m > 0` as soon as `t³ - 2c t² + 1` has a root `t = lam` in `(1, 2c]` -/
theorem greedy_pos_of_root (c lam : ℝ) (h1 : 1 < lam) (h2 : lam ≤ 2 * c) (hroot : lam ^ 3 - 2 * c * lam ^ 2 + 1 = 0)
    (hc : 1 / 2 < c) : ∀ m, 0 < (G c m).1 := by
  set p := 2 * c - lam with hp
  have hp0 : 0 ≤ p := by rw [hp]; linarith
  have hlp : lam ^ 2 * p = 1 := by rw [hp]; linear_combination -hroot
  set g : ℕ → ℝ := fun m => (G c m).1 with hg
  have g0 : g 0 = 1 := rfl
  have g1 : g 1 = 2 * c - 1 := by simp [hg, G, sty]
  have g2 : g 2 = 4 * c ^ 2 - 2 * c := by simp [hg, G, sty]; ring
  set z : ℕ → ℝ := fun i => g (i + 2) - p * g (i + 1) - p * lam * g i with hz
  have z0 : z 0 = lam * (lam - 1) := by
    simp only [hz, zero_add, g0, g1, g2, hp]; ring
  have zs : ∀ i, z (i + 1) = lam * z i := by
    intro i
    have hr : g (i + 3) = 2 * c * g (i + 2) - g i := G_rec c i
    simp only [hz]
    rw [show i + 1 + 2 = i + 3 from rfl, show i + 1 + 1 = i + 2 from rfl, hr]
    have e : 2 * c = p + lam := by rw [hp]; ring
    rw [e]
    linear_combination (g i) * hlp
  have zpos : ∀ i, 0 < z i := by
    intro i
    induction i with
    | zero => rw [z0]; exact mul_pos (by linarith) (by linarith)
    | succ i ih => rw [zs]; exact mul_pos (by linarith) ih
  have all : ∀ i, 0 < g i ∧ 0 < g (i + 1) := by
    intro i
    induction i with
    | zero => exact ⟨by rw [g0]; exact one_pos, by rw [zero_add, g1]; linarith⟩
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      have e : g (i + 2) = z i + p * g (i + 1) + p * lam * g i := by simp only [hz]; ring
      rw [show i + 1 + 1 = i + 2 from rfl, e]
      have a := zpos i
      have b : 0 ≤ p * g (i + 1) := mul_nonneg hp0 ih.2.le
      have d : 0 ≤ p * lam * g i := mul_nonneg (mul_nonneg hp0 (by linarith)) ih.1.le
      linarith
  exact fun m => (all m).1

theorem greedy_pos (c : ℝ) (hc1 : c < 1) (hc : 27 / 32 ≤ c ^ 3) : ∀ m, 0 < (G c m).1 := by
  have h94 : 9 / 10 < c := by
    by_contra h
    push_neg at h
    rcases le_or_gt c 0 with h0 | h0
    · have : c ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) h0
      linarith
    · have : c ^ 3 ≤ (9/10) ^ 3 := pow_le_pow_left₀ h0.le h 3
      norm_num at this
      linarith
  have hcont : ContinuousOn (fun t : ℝ => t ^ 3 - 2 * c * t ^ 2 + 1) (Set.Icc 1 (4 * c / 3)) :=
    (by fun_prop : Continuous (fun t : ℝ => t ^ 3 - 2 * c * t ^ 2 + 1)).continuousOn
  have hle : (1:ℝ) ≤ 4 * c / 3 := by linarith
  have f1 : (0:ℝ) < 1 ^ 3 - 2 * c * 1 ^ 2 + 1 := by norm_num; linarith
  have f2 : (4 * c / 3) ^ 3 - 2 * c * (4 * c / 3) ^ 2 + 1 ≤ 0 := by
    have : (4 * c / 3) ^ 3 - 2 * c * (4 * c / 3) ^ 2 + 1 = 1 - 32 / 27 * c ^ 3 := by ring
    rw [this]; linarith
  obtain ⟨lam, hl, hr⟩ := intermediate_value_Icc' hle hcont ⟨f2, f1.le⟩
  simp only at hr
  have l1 : 1 < lam := by
    refine lt_of_le_of_ne hl.1 (fun h => ?_)
    rw [← h] at hr
    linarith
  exact greedy_pos_of_root c lam l1 (le_trans hl.2 (by linarith)) hr (by linarith)

/-- **No chain closes** when `27/32 <= c³`, `c < 1`: with any nonnegative short bases, every leg `a_m` stays positive. -/
theorem leg_pos (c : ℝ) (hc1 : c < 1) (hc : 27 / 32 ≤ c ^ 3) (y : ℕ → ℝ) (m : ℕ) (hy : ∀ j < m, 0 ≤ y j) :
    0 < (sty c y m).1 := by
  rw [(chain_linear c y m).1]
  have h1 := greedy_pos c hc1 hc m
  have h2 : 0 ≤ ∑ j ∈ Finset.range m, y j * (G c (m - 1 - j)).1 :=
    Finset.sum_nonneg (fun j hj => mul_nonneg (hy j (Finset.mem_range.mp hj)) (greedy_pos c hc1 hc _).le)
  linarith

theorem cube_bound (n : ℕ) (hn : 19 ≤ n) : co n < 1 ∧ 27 / 32 ≤ co n ^ 3 := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨co_lt_one n (by omega), ?_⟩
  have h19 : (19:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hx : al n ≤ 2 * 3.1416 / 19 := by
    unfold al
    have hpi := Real.pi_lt_d4
    rw [div_le_div_iff₀ hn0 (by norm_num)]
    have := Real.pi_pos
    nlinarith
  have h0 : 0 ≤ al n := (al_pos n).le
  have h1 : 1 - (2 * 3.1416 / 19) ^ 2 / 2 ≤ co n := by
    unfold co
    have a := Real.one_sub_sq_div_two_le_cos (x := al n)
    have b : al n ^ 2 ≤ (2 * 3.1416 / 19) ^ 2 := pow_le_pow_left₀ h0 hx 2
    linarith
  have h2 : (0.945:ℝ) ≤ co n := le_trans (by norm_num) h1
  have h3 : (0.945:ℝ) ^ 3 ≤ co n ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
  exact le_trans (by norm_num) h3

/-- **`n >= 19`: no `Chain` exists**, for any length and any shapes. -/
theorem no_chain (n : ℕ) (hn : 19 ≤ n) (a b e y : ℕ → ℝ) (K : ℕ) : ¬ Chain n a b e y K := by
  intro H
  obtain ⟨h1, h2⟩ := cube_bound n hn
  have hst : ∀ i ≤ K + 1, sty (co n) y i = (a i, b i, e i) := by
    intro i
    induction i with
    | zero => intro _; simp [sty, H.a0, H.b0, H.e0]
    | succ i ih =>
      intro hi
      have IH := ih (by omega)
      have hiK : i ≤ K := by omega
      simp only [sty, IH, H.ra i hiK, H.rb i hiK, H.re i hiK]
  have hpos := leg_pos (co n) h1 h2 y (K + 1) (fun j hj => (H.ypos j (by omega)).le)
  rw [hst (K + 1) (le_refl _)] at hpos
  simp only at hpos
  rw [H.close] at hpos
  exact lt_irrefl _ hpos

end Erdos634.Draft.Wk104
