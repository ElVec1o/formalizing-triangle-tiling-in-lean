import Erdos634.Draft.Wk73G
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Wk73D9: the number field of the `n = 9` construction: `t = 2 cos(2π/9)` (`t³ - 3t + 1 = 0`), `u = 2 sin(2π/9)`, `x` a root of the chain closing relation, the tower `TW9`, the context `ctx9`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Thm 2 (`n >= 9`: "we omit the details"); the chain `C(9, 3)` (4 trapezoids per sector, 36 in all) is OURS (`internal notes`, generator `rs_gen` of `internal notes`).
* `t9_rel`: from `1 + Σ_{j=1}^4 2 cos(jα) = 0` (`Wk73G.sum_chebV_odd`), `(t+1)(t³-3t+1) = 1 + Σ V_j(t)`, `t + 1 > 0`.  Enclosure `10^-45` by monotonicity of `t³ - 3t + 1` on `t > 1` (`t > 1` since `α < π/3`).
* `u9 = 2 sin α`, `u² = 4 - t²`.  `x9`: root in `[xl, xu]` (width `10^-40`) of `x^4 = Σ r_i(t) x^i` (`a_3(x) = 0`) by `exists_root_rel`.
-/

namespace Erdos634.Draft.Wk73

open Erdos634.Draft.Wk72 Erdos634.Draft.Wk72.PE

noncomputable def a9 : ℝ := 2 * Real.pi / ((9 : ℕ) : ℝ)
noncomputable def t9 : ℝ := 2 * Real.cos a9
noncomputable def u9 : ℝ := 2 * Real.sin a9

theorem a9_pos : 0 < a9 := by unfold a9; positivity
theorem a9_lt_third : a9 < Real.pi / 3 := by unfold a9; push_cast; linarith [Real.pi_pos]
theorem a9_lt_half : a9 < Real.pi / 2 := by linarith [a9_lt_third, Real.pi_pos]
theorem a9_lt_pi : a9 < Real.pi := by linarith [a9_lt_third, Real.pi_pos]

theorem cos_a9_pos : 0 < Real.cos a9 :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [a9_pos, Real.pi_pos], a9_lt_half⟩

theorem sin_a9_pos : 0 < Real.sin a9 := Real.sin_pos_of_pos_of_lt_pi a9_pos a9_lt_pi

theorem t9_gt_one : 1 < t9 := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi a9_pos.le (by linarith [Real.pi_pos] : Real.pi / 3 ≤ Real.pi) a9_lt_third
  rw [Real.cos_pi_div_three] at h
  unfold t9; linarith

theorem u9_pos : 0 < u9 := by unfold u9; linarith [sin_a9_pos]

theorem t9_rel : t9 ^ 3 - 3 * t9 + 1 = 0 := by
  have hs := sum_chebV_odd 4 (by norm_num)
  have h9 : (2 * ((4 : ℕ) : ℝ) + 1) = ((9 : ℕ) : ℝ) := by norm_num
  rw [h9] at hs
  have hα : (2 * Real.pi / ((9 : ℕ) : ℝ)) = a9 := rfl
  rw [hα] at hs
  have c1 : chebV t9 1 = t9 := by simp [chebV]
  have c2 : chebV t9 2 = t9 * t9 - 2 := by simp [chebV]
  have c3 : chebV t9 3 = t9 * (t9 * t9 - 2) - t9 := by simp [chebV]
  have c4 : chebV t9 4 = t9 * (t9 * (t9 * t9 - 2) - t9) - (t9 * t9 - 2) := by simp [chebV]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs
  have e : chebV (2 * Real.cos a9) 1 + chebV (2 * Real.cos a9) 2 + chebV (2 * Real.cos a9) 3 + chebV (2 * Real.cos a9) 4 = -1 := by
    simpa using hs
  have e' : chebV t9 1 + chebV t9 2 + chebV t9 3 + chebV t9 4 = -1 := e
  rw [c1, c2, c3, c4] at e'
  have hp := t9_gt_one
  have h2 : (t9 + 1) * (t9 ^ 3 - 3 * t9 + 1) = 0 := by linear_combination e'
  rcases mul_eq_zero.mp h2 with h | h
  · linarith
  · exact h

theorem u9_sq : u9 ^ 2 = 4 - t9 ^ 2 := by
  unfold u9 t9
  have := Real.sin_sq_add_cos_sq a9
  nlinarith [this]

def tl9 : ℚ := 1532088886237956070404785301110833347871664914 / 1000000000000000000000000000000000000000000000
def tu9 : ℚ := 1532088886237956070404785301110833347871664915 / 1000000000000000000000000000000000000000000000

theorem t9_ge : (tl9 : ℝ) ≤ t9 := by
  have ht := t9_gt_one
  have hr := t9_rel
  have h1 : (1 : ℝ) < (tl9 : ℝ) := by simp only [tl9, Rat.cast_div, Rat.cast_ofNat]; norm_num
  have h2 : (tl9 : ℝ) ^ 3 - 3 * (tl9 : ℝ) + 1 < 0 := by simp only [tl9, Rat.cast_div, Rat.cast_ofNat]; norm_num
  by_contra hc
  push_neg at hc
  have key : (tl9 : ℝ) ^ 3 - 3 * (tl9 : ℝ) + 1 - (t9 ^ 3 - 3 * t9 + 1) = ((tl9 : ℝ) - t9) * ((tl9 : ℝ) ^ 2 + (tl9 : ℝ) * t9 + t9 ^ 2 - 3) := by ring
  have h0 : 0 ≤ ((tl9 : ℝ) - t9) * ((tl9 : ℝ) ^ 2 + (tl9 : ℝ) * t9 + t9 ^ 2 - 3) :=
    mul_nonneg (by linarith) (by nlinarith)
  linarith

theorem t9_le : t9 ≤ (tu9 : ℝ) := by
  have ht := t9_gt_one
  have hr := t9_rel
  have h1 : (1 : ℝ) < (tu9 : ℝ) := by simp only [tu9, Rat.cast_div, Rat.cast_ofNat]; norm_num
  have h2 : 0 < (tu9 : ℝ) ^ 3 - 3 * (tu9 : ℝ) + 1 := by simp only [tu9, Rat.cast_div, Rat.cast_ofNat]; norm_num
  by_contra hc
  push_neg at hc
  have key : t9 ^ 3 - 3 * t9 + 1 - ((tu9 : ℝ) ^ 3 - 3 * (tu9 : ℝ) + 1) = (t9 - (tu9 : ℝ)) * ((tu9 : ℝ) ^ 2 + (tu9 : ℝ) * t9 + t9 ^ 2 - 3) := by ring
  have h0 : 0 ≤ (t9 - (tu9 : ℝ)) * ((tu9 : ℝ) ^ 2 + (tu9 : ℝ) * t9 + t9 ^ 2 - 3) :=
    mul_nonneg (by linarith) (by nlinarith)
  linarith

def tI9 : IV := (tl9, tu9)

theorem t9_in : InIV tI9 t9 := ⟨t9_ge, t9_le⟩

def ul9 : ℚ := 1285575219373078652645286819814526865815119765 / 1000000000000000000000000000000000000000000000
def uu9 : ℚ := 1285575219373078652645286819814526865815119771 / 1000000000000000000000000000000000000000000000

theorem u9_ge : (ul9 : ℝ) ≤ u9 := by
  have hu := u9_pos
  have hs := u9_sq
  have hte := t9_le
  have ht0 : 0 < t9 := by linarith [t9_gt_one]
  have h1 : (ul9 : ℝ) ^ 2 ≤ 4 - (tu9 : ℝ) ^ 2 := by simp only [ul9, tu9, Rat.cast_div, Rat.cast_ofNat]; norm_num
  have h2 : 0 ≤ (ul9 : ℝ) := by simp only [ul9, Rat.cast_div, Rat.cast_ofNat]; norm_num
  by_contra hc
  push_neg at hc
  nlinarith [mul_self_nonneg (t9 - tu9), mul_nonneg ht0.le (sub_nonneg.2 hte)]

theorem u9_le : u9 ≤ (uu9 : ℝ) := by
  have hu := u9_pos
  have hs := u9_sq
  have htl := t9_ge
  have h1 : 4 - (tl9 : ℝ) ^ 2 ≤ (uu9 : ℝ) ^ 2 := by simp only [uu9, tl9, Rat.cast_div, Rat.cast_ofNat]; norm_num
  have h2 : 0 < (tl9 : ℝ) := by simp only [tl9, Rat.cast_div, Rat.cast_ofNat]; norm_num
  have h3 : 0 ≤ (uu9 : ℝ) := by simp only [uu9, Rat.cast_div, Rat.cast_ofNat]; norm_num
  by_contra hc
  push_neg at hc
  nlinarith [mul_nonneg h2.le (sub_nonneg.2 htl)]

def uI9 : IV := (ul9, uu9)

theorem u9_in : InIV uI9 u9 := ⟨u9_ge, u9_le⟩

def rel1_9 : List ℤ := [0, 3, -1]

theorem rel1_9_ok : evB zAlg t9 rel1_9 = t9 ^ rel1_9.length := by
  simp [rel1_9, evB, zAlg]
  linear_combination (-1 : ℝ) * t9_rel

noncomputable def A1_9 : Alg := polyExt zAlg rel1_9 t9 tI9 t9_in rel1_9_ok

def rel2_9 : List (List ℤ) := [[], [-1, 0, 4]]

theorem rel2_9_ok : evB A1_9 u9 rel2_9 = u9 ^ rel2_9.length := by
  simp [rel2_9, evB, A1_9, polyExt, zAlg]
  linear_combination (-1 : ℝ) * u9_sq

noncomputable def A2_9 : Alg := polyExt A1_9 rel2_9 u9 uI9 u9_in rel2_9_ok

/-- `x^4 = Σ r_i x^i` (`r_3 = 4 - 4t, r_2 = -3 + 9t - 6t², r_1 = 6 - 14t + 6t², r_0 = -2 + 6t - 3t²`): `a_3(x) = 0` modulo `t³ = 3t - 1` -/
def rel3_9 : List (List (List ℤ)) := [[[0, -4, 4]], [[-6, 9, -3]], [[6, -14, 6]], [[-3, 6, -2]]]

def xl9 : ℚ := 897245601320899355142750073559948222717 / 10000000000000000000000000000000000000000
def xu9 : ℚ := 897245601320899355142750073559948222718 / 10000000000000000000000000000000000000000

theorem x9_exists : ∃ x : ℝ, (xl9 : ℝ) ≤ x ∧ x ≤ (xu9 : ℝ) ∧ evB A2_9 x rel3_9 = x ^ rel3_9.length :=
  exists_root_rel A2_9 rel3_9 xl9 xu9 (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def x9 : ℝ := Classical.choose x9_exists

theorem x9_ge : (xl9 : ℝ) ≤ x9 := (Classical.choose_spec x9_exists).1
theorem x9_le : x9 ≤ (xu9 : ℝ) := (Classical.choose_spec x9_exists).2.1
theorem x9_rel : evB A2_9 x9 rel3_9 = x9 ^ rel3_9.length := (Classical.choose_spec x9_exists).2.2

def xI9 : IV := (xl9, xu9)

theorem x9_in : InIV xI9 x9 := ⟨x9_ge, x9_le⟩

theorem x9_pos : 0 < x9 := by
  have := x9_ge
  have h : (0 : ℝ) < (xl9 : ℝ) := by simp only [xl9, Rat.cast_div, Rat.cast_ofNat]; norm_num
  linarith

noncomputable def TW9 : Alg := polyExt A2_9 rel3_9 x9 xI9 x9_in x9_rel

def tG9 : List (List (List ℤ)) := [[[1, 0]]]
def sG9 : List (List (List ℤ)) := [[[1], []]]
def xG9 : List (List (List ℤ)) := [[[1]], []]

theorem ev_t9 : TW9.ev tG9 = t9 := by
  simp [tG9, TW9, A2_9, A1_9, polyExt, evB, zAlg]

theorem ev_s9 : TW9.ev sG9 = u9 := by
  simp [sG9, TW9, A2_9, A1_9, polyExt, evB, zAlg]

theorem ev_x9 : TW9.ev xG9 = x9 := by
  simp [xG9, TW9, A2_9, A1_9, polyExt, evB, zAlg]

/-- the context for `n = 9` over the lazy algebra -/
noncomputable def ctx9 : Ctx (fastAlg TW9) (2 * Real.pi / ((9 : ℕ) : ℝ)) where
  tE := lift TW9 tG9
  sE := lift TW9 sG9
  xE := lift TW9 xG9
  ev_t := by
    show TW9.ev tG9 = _
    rw [ev_t9]; rfl
  ev_s := by
    show TW9.ev sG9 = _
    rw [ev_s9]; rfl
  hα0 := a9_pos
  hα1 := a9_lt_half
  x_pos := by
    show 0 < TW9.ev xG9
    rw [ev_x9]; exact x9_pos

end Erdos634.Draft.Wk73
