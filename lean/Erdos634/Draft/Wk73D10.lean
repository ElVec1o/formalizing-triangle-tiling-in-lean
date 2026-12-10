import Erdos634.Draft.Wk73C
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Wk73D10: the number field of the `n = 10` construction: `t = 2 cos(π/5) = (1+√5)/2`, `u = 2 sin(π/5)`, `x` a root of the chain closing relation, the tower `TW10`, and the context `ctx10`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Thm 2 (`n >= 9`: "we omit the details"); the chain `C(10, 4)` (5 trapezoids per sector, 50 in all) is OURS (`internal notes`, generator `rs_gen` of `internal notes`).
* `t10 = 2 cos(π/5) = (1+√5)/2` (`t10_sq : t² = t + 1`), enclosure `10^-45` (proved from `√5`).
* `u10 = 2 sin(π/5)`, `u² = 4 - t²` (`= 3 - t`), enclosure proved from the relation.
* `x10`: root in `[xl, xu]` (width `10^-40`) of `x^5 = Σ r_i(t) x^i` (`a_4(x) = 0`, reduced by `t² = t + 1`), by `exists_root_rel` (IVT).
* `TW10 = polyExt (polyExt (polyExt zAlg [1,1]) [[],[-1,3]]) rel3`.
-/

namespace Erdos634.Draft.Wk73

open Erdos634.Draft.Wk72 Erdos634.Draft.Wk72.PE

noncomputable def a10 : ℝ := 2 * Real.pi / ((10 : ℕ) : ℝ)

theorem a10_eq : a10 = Real.pi / 5 := by unfold a10; push_cast; ring

noncomputable def t10 : ℝ := 2 * Real.cos a10
noncomputable def u10 : ℝ := 2 * Real.sin a10

theorem t10_eq : t10 = (1 + Real.sqrt 5) / 2 := by unfold t10; rw [a10_eq, Real.cos_pi_div_five]; ring

theorem t10_sq : t10 ^ 2 = t10 + 1 := by
  rw [t10_eq]
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  nlinarith [this]

def tl10 : ℚ := 1618033988749894848204586834365638117720309179 / 1000000000000000000000000000000000000000000000
def tu10 : ℚ := 1618033988749894848204586834365638117720309180 / 1000000000000000000000000000000000000000000000

theorem t10_ge : (tl10 : ℝ) ≤ t10 := by
  rw [t10_eq]
  have h : (2 * (tl10 : ℝ) - 1) ≤ Real.sqrt 5 := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    simp only [tl10, Rat.cast_div, Rat.cast_ofNat]; norm_num
  linarith

theorem t10_le : t10 ≤ (tu10 : ℝ) := by
  rw [t10_eq]
  have h : Real.sqrt 5 ≤ (2 * (tu10 : ℝ) - 1) := by
    refine Real.sqrt_le_iff.mpr ⟨?_, ?_⟩
    · simp only [tu10, Rat.cast_div, Rat.cast_ofNat]; norm_num
    · simp only [tu10, Rat.cast_div, Rat.cast_ofNat]; norm_num
  linarith

def tI10 : IV := (tl10, tu10)

theorem t10_in : InIV tI10 t10 := ⟨t10_ge, t10_le⟩

theorem a10_pos : 0 < a10 := by unfold a10; positivity
theorem a10_lt_half : a10 < Real.pi / 2 := by rw [a10_eq]; linarith [Real.pi_pos]
theorem a10_lt_pi : a10 < Real.pi := by rw [a10_eq]; linarith [Real.pi_pos]

theorem cos_a10_pos : 0 < Real.cos a10 :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [a10_pos, Real.pi_pos], a10_lt_half⟩

theorem sin_a10_pos : 0 < Real.sin a10 := Real.sin_pos_of_pos_of_lt_pi a10_pos a10_lt_pi

theorem t10_pos : 0 < t10 := by unfold t10; linarith [cos_a10_pos]
theorem u10_pos : 0 < u10 := by unfold u10; linarith [sin_a10_pos]

theorem u10_sq : u10 ^ 2 = 4 - t10 ^ 2 := by
  unfold u10 t10
  have := Real.sin_sq_add_cos_sq a10
  nlinarith [this]

def ul10 : ℚ := 1175570504584946258337411909278145537195304872 / 1000000000000000000000000000000000000000000000
def uu10 : ℚ := 1175570504584946258337411909278145537195304878 / 1000000000000000000000000000000000000000000000

theorem u10_ge : (ul10 : ℝ) ≤ u10 := by
  have hu := u10_pos
  have hs := u10_sq
  have hte := t10_le
  have ht0 := t10_pos
  have h1 : (ul10 : ℝ) ^ 2 ≤ 4 - (tu10 : ℝ) ^ 2 := by simp only [ul10, tu10, Rat.cast_div, Rat.cast_ofNat]; norm_num
  have h2 : 0 ≤ (ul10 : ℝ) := by simp only [ul10, Rat.cast_div, Rat.cast_ofNat]; norm_num
  by_contra hc
  push_neg at hc
  nlinarith [mul_self_nonneg (t10 - tu10), mul_nonneg ht0.le (sub_nonneg.2 hte)]

theorem u10_le : u10 ≤ (uu10 : ℝ) := by
  have hu := u10_pos
  have hs := u10_sq
  have htl := t10_ge
  have h1 : 4 - (tl10 : ℝ) ^ 2 ≤ (uu10 : ℝ) ^ 2 := by simp only [uu10, tl10, Rat.cast_div, Rat.cast_ofNat]; norm_num
  have h2 : 0 < (tl10 : ℝ) := by simp only [tl10, Rat.cast_div, Rat.cast_ofNat]; norm_num
  have h3 : 0 ≤ (uu10 : ℝ) := by simp only [uu10, Rat.cast_div, Rat.cast_ofNat]; norm_num
  by_contra hc
  push_neg at hc
  nlinarith [mul_nonneg h2.le (sub_nonneg.2 htl)]

def uI10 : IV := (ul10, uu10)

theorem u10_in : InIV uI10 u10 := ⟨u10_ge, u10_le⟩

def rel1_10 : List ℤ := [1, 1]

theorem rel1_10_ok : evB zAlg t10 rel1_10 = t10 ^ rel1_10.length := by
  simp [rel1_10, evB, zAlg]
  linear_combination (-1 : ℝ) * t10_sq

noncomputable def A1_10 : Alg := polyExt zAlg rel1_10 t10 tI10 t10_in rel1_10_ok

def rel2_10 : List (List ℤ) := [[], [-1, 3]]

theorem rel2_10_ok : evB A1_10 u10 rel2_10 = u10 ^ rel2_10.length := by
  simp [rel2_10, evB, A1_10, polyExt, zAlg]
  linear_combination (-1 : ℝ) * u10_sq + t10_sq

noncomputable def A2_10 : Alg := polyExt A1_10 rel2_10 u10 uI10 u10_in rel2_10_ok

/-- `x^5 = Σ r_i x^i`, `r_i ∈ Z[t]` (big-endian in `t`, as an element of `A2` with zero `u`-part): `a_4(x) = 0` modulo `t² = t + 1` -/
def rel3_10 : List (List (List ℤ)) := [[[-5, 5]], [[6, -16]], [[-11, 12]], [[4, -9]], [[-1, 2]]]

def xl10 : ℚ := 1160746167732821556104016159821767374908 / 10000000000000000000000000000000000000000
def xu10 : ℚ := 1160746167732821556104016159821767374909 / 10000000000000000000000000000000000000000

theorem x10_exists : ∃ x : ℝ, (xl10 : ℝ) ≤ x ∧ x ≤ (xu10 : ℝ) ∧ evB A2_10 x rel3_10 = x ^ rel3_10.length :=
  exists_root_rel A2_10 rel3_10 xl10 xu10 (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def x10 : ℝ := Classical.choose x10_exists

theorem x10_ge : (xl10 : ℝ) ≤ x10 := (Classical.choose_spec x10_exists).1
theorem x10_le : x10 ≤ (xu10 : ℝ) := (Classical.choose_spec x10_exists).2.1
theorem x10_rel : evB A2_10 x10 rel3_10 = x10 ^ rel3_10.length := (Classical.choose_spec x10_exists).2.2

def xI10 : IV := (xl10, xu10)

theorem x10_in : InIV xI10 x10 := ⟨x10_ge, x10_le⟩

theorem x10_pos : 0 < x10 := by
  have := x10_ge
  have h : (0 : ℝ) < (xl10 : ℝ) := by simp only [xl10, Rat.cast_div, Rat.cast_ofNat]; norm_num
  linarith

noncomputable def TW10 : Alg := polyExt A2_10 rel3_10 x10 xI10 x10_in x10_rel

def tG10 : List (List (List ℤ)) := [[[1, 0]]]
def sG10 : List (List (List ℤ)) := [[[1], []]]
def xG10 : List (List (List ℤ)) := [[[1]], []]

theorem ev_t10 : TW10.ev tG10 = t10 := by
  simp [tG10, TW10, A2_10, A1_10, polyExt, evB, zAlg]

theorem ev_s10 : TW10.ev sG10 = u10 := by
  simp [sG10, TW10, A2_10, A1_10, polyExt, evB, zAlg]

theorem ev_x10 : TW10.ev xG10 = x10 := by
  simp [xG10, TW10, A2_10, A1_10, polyExt, evB, zAlg]

/-- the context for `n = 10` over the lazy algebra -/
noncomputable def ctx10 : Ctx (fastAlg TW10) (2 * Real.pi / ((10 : ℕ) : ℝ)) where
  tE := lift TW10 tG10
  sE := lift TW10 sG10
  xE := lift TW10 xG10
  ev_t := by
    show TW10.ev tG10 = _
    rw [ev_t10]; rfl
  ev_s := by
    show TW10.ev sG10 = _
    rw [ev_s10]; rfl
  hα0 := by positivity
  hα1 := a10_lt_half
  x_pos := by
    show 0 < TW10.ev xG10
    rw [ev_x10]; exact x10_pos

end Erdos634.Draft.Wk73
