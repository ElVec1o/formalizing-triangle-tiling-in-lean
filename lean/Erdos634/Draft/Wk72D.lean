import Erdos634.Draft.Wk72C
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Wk72D: the three real generators of the `n = 7` construction and their rational enclosures

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425 (Theorem 2, the chain for `n = 7`; the exact `k = 2` closing is OURS, `internal notes`).
With `α = 2π/7`:
* `t7 = 2 cos α` satisfies `t³ + t² - 2t - 1 = 0` (`t7_rel`), `1 < t7`, and `tlQ ≤ t7 ≤ tuQ` (width `10^-45`).
* `u7 = 2 sin α` satisfies `u² = 4 - t²`, `ulQ ≤ u7 ≤ uuQ`.
* `x7` is a root of `x³ = (3 - 3t) x² + (-3t² + 4t - 1) x + (2t² - 2t)` (this is `a_2(x) = 0` of the chain `a_{j+1} = (x+t)a_j - x a_{j-1} - a_{j-2}`, `(a_{-3},a_{-2},a_{-1}) = (1,0,1)`,
  reduced by `t³ = -t² + 2t + 1`), obtained by the intermediate value theorem in `[xlQ, xuQ]` (width `10^-33`); the enclosures are proved, not assumed.
The constants were found with `bc` (untrusted); every enclosure is re-proved here.
-/

namespace Erdos634.Draft.Wk72

noncomputable def a7 : ℝ := 2 * Real.pi / 7
noncomputable def t7 : ℝ := 2 * Real.cos a7
noncomputable def u7 : ℝ := 2 * Real.sin a7

def tlQ : ℚ := 1246979603717467061050009768008479621264549461 / 1000000000000000000000000000000000000000000000
def tuQ : ℚ := 1246979603717467061050009768008479621264549462 / 1000000000000000000000000000000000000000000000
def ulQ : ℚ := 1563662964936059617416889053348115500464669037 / 1000000000000000000000000000000000000000000000
def uuQ : ℚ := 1563662964936059617416889053348115500464669040 / 1000000000000000000000000000000000000000000000
def xlQ : ℚ := 484648642501196988954137518607197 / 1000000000000000000000000000000000
def xuQ : ℚ := 484648642501196988954137518607198 / 1000000000000000000000000000000000

theorem a7_pos : 0 < a7 := by unfold a7; positivity
theorem a7_lt_half : a7 < Real.pi / 2 := by unfold a7; nlinarith [Real.pi_pos]
theorem a7_lt_pi : a7 < Real.pi := by unfold a7; nlinarith [Real.pi_pos]

theorem cos_a7_pos : 0 < Real.cos a7 :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [a7_pos, Real.pi_pos], a7_lt_half⟩

theorem cos_a7_lt_one : Real.cos a7 < 1 := by
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) a7_lt_pi.le a7_pos
  simpa using this

theorem sin_a7_pos : 0 < Real.sin a7 := Real.sin_pos_of_pos_of_lt_pi a7_pos a7_lt_pi

theorem t7_pos : 0 < t7 := by unfold t7; linarith [cos_a7_pos]

theorem t7_rel : t7 ^ 3 + t7 ^ 2 - 2 * t7 - 1 = 0 := by
  have h1 : Real.cos (4 * a7) = Real.cos (3 * a7) := by
    have : 4 * a7 = 2 * Real.pi - 3 * a7 := by unfold a7; ring
    rw [this, Real.cos_two_pi_sub]
  have h2 : Real.cos (4 * a7) = 2 * (2 * Real.cos a7 ^ 2 - 1) ^ 2 - 1 := by
    have : 4 * a7 = 2 * (2 * a7) := by ring
    rw [this, Real.cos_two_mul, Real.cos_two_mul]
  rw [h2, Real.cos_three_mul] at h1
  have hc := cos_a7_lt_one
  have hne : Real.cos a7 - 1 ≠ 0 := by linarith
  have h3 : (Real.cos a7 - 1) * (8 * Real.cos a7 ^ 3 + 4 * Real.cos a7 ^ 2 - 4 * Real.cos a7 - 1) = 0 := by
    linear_combination h1
  have h4 := (mul_eq_zero.mp h3).resolve_left hne
  unfold t7
  linear_combination h4

theorem t7_gt_one : 1 < t7 := by
  have hp := t7_pos
  have hr := t7_rel
  by_contra h
  push_neg at h
  nlinarith [mul_nonneg (sq_nonneg t7) (sub_nonneg.2 h), mul_nonneg hp.le (sub_nonneg.2 h)]

theorem root_lower {L : ℝ} (hL : 1 < L) (h : L ^ 3 + L ^ 2 - 2 * L - 1 < 0) : L < t7 := by
  have ht := t7_gt_one
  have hr := t7_rel
  by_contra hc
  push_neg at hc
  have key : L ^ 3 + L ^ 2 - 2 * L - 1 - (t7 ^ 3 + t7 ^ 2 - 2 * t7 - 1) = (L - t7) * (L ^ 2 + L * t7 + t7 ^ 2 + L + t7 - 2) := by ring
  have h0 : 0 ≤ (L - t7) * (L ^ 2 + L * t7 + t7 ^ 2 + L + t7 - 2) :=
    mul_nonneg (sub_nonneg.2 hc) (by nlinarith)
  linarith

theorem root_upper {U : ℝ} (hU : 1 < U) (h : 0 < U ^ 3 + U ^ 2 - 2 * U - 1) : t7 < U := by
  have ht := t7_gt_one
  have hr := t7_rel
  by_contra hc
  push_neg at hc
  have key : t7 ^ 3 + t7 ^ 2 - 2 * t7 - 1 - (U ^ 3 + U ^ 2 - 2 * U - 1) = (t7 - U) * (U ^ 2 + U * t7 + t7 ^ 2 + U + t7 - 2) := by ring
  have h0 : 0 ≤ (t7 - U) * (U ^ 2 + U * t7 + t7 ^ 2 + U + t7 - 2) :=
    mul_nonneg (sub_nonneg.2 hc) (by nlinarith)
  linarith

theorem t7_ge : (tlQ : ℝ) ≤ t7 := by
  have h1 : (1 : ℝ) < (tlQ : ℝ) := by simp only [tlQ, Rat.cast_div, Rat.cast_ofNat]; norm_num
  have h2 : (tlQ : ℝ) ^ 3 + (tlQ : ℝ) ^ 2 - 2 * (tlQ : ℝ) - 1 < 0 := by simp only [tlQ, Rat.cast_div, Rat.cast_ofNat]; norm_num
  exact (root_lower h1 h2).le

theorem t7_le : t7 ≤ (tuQ : ℝ) := by
  have h1 : (1 : ℝ) < (tuQ : ℝ) := by simp only [tuQ, Rat.cast_div, Rat.cast_ofNat]; norm_num
  have h2 : 0 < (tuQ : ℝ) ^ 3 + (tuQ : ℝ) ^ 2 - 2 * (tuQ : ℝ) - 1 := by simp only [tuQ, Rat.cast_div, Rat.cast_ofNat]; norm_num
  exact (root_upper h1 h2).le

theorem u7_pos : 0 < u7 := by unfold u7; linarith [sin_a7_pos]

theorem u7_sq : u7 ^ 2 = 4 - t7 ^ 2 := by
  unfold u7 t7
  have := Real.sin_sq_add_cos_sq a7
  nlinarith [this]

theorem u7_ge : (ulQ : ℝ) ≤ u7 := by
  have hu := u7_pos
  have hs := u7_sq
  have hte := t7_le
  have ht0 := t7_pos
  have h1 : (ulQ : ℝ) ^ 2 ≤ 4 - (tuQ : ℝ) ^ 2 := by simp only [ulQ, tuQ, Rat.cast_div, Rat.cast_ofNat]; norm_num
  have h2 : 0 ≤ (ulQ : ℝ) := by simp only [ulQ, Rat.cast_div, Rat.cast_ofNat]; norm_num
  by_contra hc
  push_neg at hc
  nlinarith [mul_self_nonneg (t7 - tuQ), mul_nonneg ht0.le (sub_nonneg.2 hte)]

theorem u7_le : u7 ≤ (uuQ : ℝ) := by
  have hu := u7_pos
  have hs := u7_sq
  have htl := t7_ge
  have h1 : 4 - (tlQ : ℝ) ^ 2 ≤ (uuQ : ℝ) ^ 2 := by simp only [uuQ, tlQ, Rat.cast_div, Rat.cast_ofNat]; norm_num
  have h2 : 0 < (tlQ : ℝ) := by simp only [tlQ, Rat.cast_div, Rat.cast_ofNat]; norm_num
  have h3 : 0 ≤ (uuQ : ℝ) := by simp only [uuQ, Rat.cast_div, Rat.cast_ofNat]; norm_num
  by_contra hc
  push_neg at hc
  nlinarith [mul_nonneg h2.le (sub_nonneg.2 htl)]

/-- the closing relation of the chain as a function of `y = x` -/
noncomputable def fx (y : ℝ) : ℝ := y ^ 3 - (3 - 3 * t7) * y ^ 2 - (-3 * t7 ^ 2 + 4 * t7 - 1) * y - (2 * t7 ^ 2 - 2 * t7)

theorem fx_cont : Continuous fx := by unfold fx; fun_prop

theorem fx_xl : fx (xlQ : ℝ) ≤ 0 := by
  have h1 := t7_ge
  have hY : (3 * (xlQ : ℝ) - 2) < 0 := by simp only [xlQ, Rat.cast_div, Rat.cast_ofNat]; norm_num
  have hF : (3 * (xlQ : ℝ) - 2) * (tlQ : ℝ) ^ 2 + (3 * (xlQ : ℝ) ^ 2 - 4 * (xlQ : ℝ) + 2) * (tlQ : ℝ)
      + ((xlQ : ℝ) ^ 3 - 3 * (xlQ : ℝ) ^ 2 + (xlQ : ℝ)) < 0 := by
    simp only [xlQ, tlQ, Rat.cast_div, Rat.cast_ofNat]; norm_num
  have hB : (3 * (xlQ : ℝ) - 2) * (2 * (tlQ : ℝ)) + (3 * (xlQ : ℝ) ^ 2 - 4 * (xlQ : ℝ) + 2) < 0 := by
    simp only [xlQ, tlQ, Rat.cast_div, Rat.cast_ofNat]; norm_num
  have hid : fx (xlQ : ℝ) = ((3 * (xlQ : ℝ) - 2) * (tlQ : ℝ) ^ 2 + (3 * (xlQ : ℝ) ^ 2 - 4 * (xlQ : ℝ) + 2) * (tlQ : ℝ)
      + ((xlQ : ℝ) ^ 3 - 3 * (xlQ : ℝ) ^ 2 + (xlQ : ℝ))) +
      (t7 - tlQ) * ((3 * (xlQ : ℝ) - 2) * (t7 + tlQ) + (3 * (xlQ : ℝ) ^ 2 - 4 * (xlQ : ℝ) + 2)) := by
    unfold fx; ring
  have hbr : (3 * (xlQ : ℝ) - 2) * (t7 + tlQ) + (3 * (xlQ : ℝ) ^ 2 - 4 * (xlQ : ℝ) + 2) < 0 := by
    nlinarith [mul_nonneg (neg_nonneg.2 hY.le) (sub_nonneg.2 h1)]
  have := mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 hbr.le)
  rw [hid]
  nlinarith

theorem fx_xu : 0 ≤ fx (xuQ : ℝ) := by
  have h1 := t7_le
  have h0 := t7_ge
  have hY : (3 * (xuQ : ℝ) - 2) < 0 := by simp only [xuQ, Rat.cast_div, Rat.cast_ofNat]; norm_num
  have hF : 0 < (3 * (xuQ : ℝ) - 2) * (tuQ : ℝ) ^ 2 + (3 * (xuQ : ℝ) ^ 2 - 4 * (xuQ : ℝ) + 2) * (tuQ : ℝ)
      + ((xuQ : ℝ) ^ 3 - 3 * (xuQ : ℝ) ^ 2 + (xuQ : ℝ)) := by
    simp only [xuQ, tuQ, Rat.cast_div, Rat.cast_ofNat]; norm_num
  have hB : (3 * (xuQ : ℝ) - 2) * (2 * (tlQ : ℝ)) + (3 * (xuQ : ℝ) ^ 2 - 4 * (xuQ : ℝ) + 2) < 0 := by
    simp only [xuQ, tlQ, Rat.cast_div, Rat.cast_ofNat]; norm_num
  have hlu : (tlQ : ℝ) ≤ (tuQ : ℝ) := by simp only [tuQ, tlQ, Rat.cast_div, Rat.cast_ofNat]; norm_num
  have hid : fx (xuQ : ℝ) = ((3 * (xuQ : ℝ) - 2) * (tuQ : ℝ) ^ 2 + (3 * (xuQ : ℝ) ^ 2 - 4 * (xuQ : ℝ) + 2) * (tuQ : ℝ)
      + ((xuQ : ℝ) ^ 3 - 3 * (xuQ : ℝ) ^ 2 + (xuQ : ℝ))) +
      (t7 - tuQ) * ((3 * (xuQ : ℝ) - 2) * (t7 + tuQ) + (3 * (xuQ : ℝ) ^ 2 - 4 * (xuQ : ℝ) + 2)) := by
    unfold fx; ring
  have hbr : (3 * (xuQ : ℝ) - 2) * (t7 + tuQ) + (3 * (xuQ : ℝ) ^ 2 - 4 * (xuQ : ℝ) + 2) < 0 := by
    nlinarith [mul_nonneg (neg_nonneg.2 hY.le) (sub_nonneg.2 h0), mul_nonneg (neg_nonneg.2 hY.le) (sub_nonneg.2 hlu)]
  have := mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 hbr.le)
  rw [hid]
  nlinarith

theorem x7_exists : ∃ x : ℝ, (xlQ : ℝ) ≤ x ∧ x ≤ (xuQ : ℝ) ∧ fx x = 0 := by
  have hle : (xlQ : ℝ) ≤ (xuQ : ℝ) := by simp only [xuQ, xlQ, Rat.cast_div, Rat.cast_ofNat]; norm_num
  obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := intermediate_value_Icc hle fx_cont.continuousOn ⟨fx_xl, fx_xu⟩
  exact ⟨x, hx1, hx2, hx⟩

noncomputable def x7 : ℝ := Classical.choose x7_exists

theorem x7_ge : (xlQ : ℝ) ≤ x7 := (Classical.choose_spec x7_exists).1
theorem x7_le : x7 ≤ (xuQ : ℝ) := (Classical.choose_spec x7_exists).2.1
theorem x7_rel : x7 ^ 3 = (3 - 3 * t7) * x7 ^ 2 + (-3 * t7 ^ 2 + 4 * t7 - 1) * x7 + (2 * t7 ^ 2 - 2 * t7) := by
  have h : fx x7 = 0 := (Classical.choose_spec x7_exists).2.2
  unfold fx at h
  linear_combination h

theorem x7_pos : 0 < x7 := by
  have := x7_ge
  have h : (0 : ℝ) < (xlQ : ℝ) := by simp only [xlQ, Rat.cast_div, Rat.cast_ofNat]; norm_num
  linarith

end Erdos634.Draft.Wk72
