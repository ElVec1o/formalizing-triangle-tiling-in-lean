import Erdos634.Draft.Wk73G
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Wk73D11: the number field of the `n = 11` construction: `t = 2 cos(2π/11)` (a quintic), `u = 2 sin(2π/11)`, `x` a root of the chain closing relation, the tower `TW11`, the context `ctx11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Thm 2 (`n >= 9`: "we omit the details"); the chain `C(11, 5)` (6 trapezoids per sector, 66 in all) is OURS (`internal notes`, generator `rs_gen` of `internal notes`).
* `t11_rel`: `t⁵ + t⁴ - 4t³ - 3t² + 3t + 1 = 1 + Σ_{j=1}^5 V_j(t) = 0` (`Wk73G.sum_chebV_odd 5`).  `t > 3/2` from `cos x ≥ 1 - x²/2` and `π < 3.15`.
  The quintic is strictly increasing on `[3/2, ∞)` (Taylor coefficients at `3/2` are `-2.09375, 5.8125, 26.25, 24.5, 8.5, 1`), which gives the enclosure `10^-45`.
* `u11 = 2 sin α`, `u² = 4 - t²`.  `x11`: root in `[xl, xu]` (width `10^-40`) of `x^6 = Σ r_i(t) x^i` (`a_5(x) = 0`) by `exists_root_rel`.
-/

namespace Erdos634.Draft.Wk73

open Erdos634.Draft.Wk72 Erdos634.Draft.Wk72.PE

noncomputable def a11 : ℝ := 2 * Real.pi / ((11 : ℕ) : ℝ)
noncomputable def t11 : ℝ := 2 * Real.cos a11
noncomputable def u11 : ℝ := 2 * Real.sin a11

theorem a11_pos : 0 < a11 := by unfold a11; positivity
theorem a11_lt_half : a11 < Real.pi / 2 := by unfold a11; push_cast; linarith [Real.pi_pos]
theorem a11_lt_pi : a11 < Real.pi := by linarith [a11_lt_half, Real.pi_pos]

theorem sin_a11_pos : 0 < Real.sin a11 := Real.sin_pos_of_pos_of_lt_pi a11_pos a11_lt_pi

theorem t11_gt : (3 : ℝ) / 2 < t11 := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := a11)
  have h2 : a11 < 0.574 := by
    unfold a11; push_cast
    have := Real.pi_lt_d2
    rw [div_lt_iff₀ (by norm_num)]
    nlinarith
  have h3 : 0 < a11 := a11_pos
  unfold t11
  nlinarith

theorem u11_pos : 0 < u11 := by unfold u11; linarith [sin_a11_pos]

theorem t11_rel : t11 ^ 5 + t11 ^ 4 - 4 * t11 ^ 3 - 3 * t11 ^ 2 + 3 * t11 + 1 = 0 := by
  have hs := sum_chebV_odd 5 (by norm_num)
  have h11 : (2 * ((5 : ℕ) : ℝ) + 1) = ((11 : ℕ) : ℝ) := by norm_num
  rw [h11] at hs
  have hα : (2 * Real.pi / ((11 : ℕ) : ℝ)) = a11 := rfl
  rw [hα] at hs
  have c1 : chebV t11 1 = t11 := by simp [chebV]
  have c2 : chebV t11 2 = t11 * t11 - 2 := by simp [chebV]
  have c3 : chebV t11 3 = t11 * (t11 * t11 - 2) - t11 := by simp [chebV]
  have c4 : chebV t11 4 = t11 * (t11 * (t11 * t11 - 2) - t11) - (t11 * t11 - 2) := by simp [chebV]
  have c5 : chebV t11 5 = t11 * (t11 * (t11 * (t11 * t11 - 2) - t11) - (t11 * t11 - 2)) - (t11 * (t11 * t11 - 2) - t11) := by simp [chebV]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs
  have e : chebV (2 * Real.cos a11) 1 + chebV (2 * Real.cos a11) 2 + chebV (2 * Real.cos a11) 3 + chebV (2 * Real.cos a11) 4 + chebV (2 * Real.cos a11) 5 = -1 := by
    simpa using hs
  have e' : chebV t11 1 + chebV t11 2 + chebV t11 3 + chebV t11 4 + chebV t11 5 = -1 := e
  rw [c1, c2, c3, c4, c5] at e'
  linear_combination e'

theorem u11_sq : u11 ^ 2 = 4 - t11 ^ 2 := by
  unfold u11 t11
  have := Real.sin_sq_add_cos_sq a11
  nlinarith [this]

def tl11 : ℚ := 1682507065662362337723623297838735435026584996 / 1000000000000000000000000000000000000000000000
def tu11 : ℚ := 1682507065662362337723623297838735435026584997 / 1000000000000000000000000000000000000000000000

/-- monotonicity of the quintic beyond `3/2`: `P(L) - P(t) ≥ 0` for `3/2 ≤ t ≤ L` -/
theorem quint_mono {L t : ℝ} (ht : (3 : ℝ) / 2 ≤ t) (hLt : t ≤ L) :
    (t ^ 5 + t ^ 4 - 4 * t ^ 3 - 3 * t ^ 2 + 3 * t + 1) ≤ (L ^ 5 + L ^ 4 - 4 * L ^ 3 - 3 * L ^ 2 + 3 * L + 1) := by
  have hs : 0 ≤ t - 3 / 2 := by linarith
  have hS : t - 3 / 2 ≤ L - 3 / 2 := by linarith
  have p1 : (t - 3 / 2) ^ 1 ≤ (L - 3 / 2) ^ 1 := pow_le_pow_left₀ hs hS 1
  have p2 : (t - 3 / 2) ^ 2 ≤ (L - 3 / 2) ^ 2 := pow_le_pow_left₀ hs hS 2
  have p3 : (t - 3 / 2) ^ 3 ≤ (L - 3 / 2) ^ 3 := pow_le_pow_left₀ hs hS 3
  have p4 : (t - 3 / 2) ^ 4 ≤ (L - 3 / 2) ^ 4 := pow_le_pow_left₀ hs hS 4
  have p5 : (t - 3 / 2) ^ 5 ≤ (L - 3 / 2) ^ 5 := pow_le_pow_left₀ hs hS 5
  have e : ∀ y : ℝ, y ^ 5 + y ^ 4 - 4 * y ^ 3 - 3 * y ^ 2 + 3 * y + 1 =
      (-67 / 32) + (93 / 16) * (y - 3 / 2) + (105 / 4) * (y - 3 / 2) ^ 2 + (49 / 2) * (y - 3 / 2) ^ 3 + (17 / 2) * (y - 3 / 2) ^ 4 + (y - 3 / 2) ^ 5 := by
    intro y; ring
  rw [e t, e L]
  simp only [pow_one] at p1
  nlinarith [p1, p2, p3, p4, p5]

theorem t11_ge : (tl11 : ℝ) ≤ t11 := by
  have ht := t11_gt
  have hr := t11_rel
  have h1 : (3 : ℝ) / 2 ≤ (tl11 : ℝ) := by simp only [tl11, Rat.cast_div, Rat.cast_ofNat]; norm_num
  have h2 : (tl11 : ℝ) ^ 5 + (tl11 : ℝ) ^ 4 - 4 * (tl11 : ℝ) ^ 3 - 3 * (tl11 : ℝ) ^ 2 + 3 * (tl11 : ℝ) + 1 < 0 := by
    simp only [tl11, Rat.cast_div, Rat.cast_ofNat]; norm_num
  by_contra hc
  push_neg at hc
  have := quint_mono ht.le hc.le
  linarith

theorem t11_le : t11 ≤ (tu11 : ℝ) := by
  have ht := t11_gt
  have hr := t11_rel
  have h1 : (3 : ℝ) / 2 ≤ (tu11 : ℝ) := by simp only [tu11, Rat.cast_div, Rat.cast_ofNat]; norm_num
  have h2 : 0 < (tu11 : ℝ) ^ 5 + (tu11 : ℝ) ^ 4 - 4 * (tu11 : ℝ) ^ 3 - 3 * (tu11 : ℝ) ^ 2 + 3 * (tu11 : ℝ) + 1 := by
    simp only [tu11, Rat.cast_div, Rat.cast_ofNat]; norm_num
  by_contra hc
  push_neg at hc
  have := quint_mono h1 hc.le
  linarith

def tI11 : IV := (tl11, tu11)

theorem t11_in : InIV tI11 t11 := ⟨t11_ge, t11_le⟩

def ul11 : ℚ := 1081281634911195164215271908637383390863541212 / 1000000000000000000000000000000000000000000000
def uu11 : ℚ := 1081281634911195164215271908637383390863541219 / 1000000000000000000000000000000000000000000000

theorem u11_ge : (ul11 : ℝ) ≤ u11 := by
  have hu := u11_pos
  have hs := u11_sq
  have hte := t11_le
  have ht0 : 0 < t11 := by linarith [t11_gt]
  have h1 : (ul11 : ℝ) ^ 2 ≤ 4 - (tu11 : ℝ) ^ 2 := by simp only [ul11, tu11, Rat.cast_div, Rat.cast_ofNat]; norm_num
  have h2 : 0 ≤ (ul11 : ℝ) := by simp only [ul11, Rat.cast_div, Rat.cast_ofNat]; norm_num
  by_contra hc
  push_neg at hc
  nlinarith [mul_self_nonneg (t11 - tu11), mul_nonneg ht0.le (sub_nonneg.2 hte)]

theorem u11_le : u11 ≤ (uu11 : ℝ) := by
  have hu := u11_pos
  have hs := u11_sq
  have htl := t11_ge
  have h1 : 4 - (tl11 : ℝ) ^ 2 ≤ (uu11 : ℝ) ^ 2 := by simp only [uu11, tl11, Rat.cast_div, Rat.cast_ofNat]; norm_num
  have h2 : 0 < (tl11 : ℝ) := by simp only [tl11, Rat.cast_div, Rat.cast_ofNat]; norm_num
  have h3 : 0 ≤ (uu11 : ℝ) := by simp only [uu11, Rat.cast_div, Rat.cast_ofNat]; norm_num
  by_contra hc
  push_neg at hc
  nlinarith [mul_nonneg h2.le (sub_nonneg.2 htl)]

def uI11 : IV := (ul11, uu11)

theorem u11_in : InIV uI11 u11 := ⟨u11_ge, u11_le⟩

def rel1_11 : List ℤ := [-1, 4, 3, -3, -1]

theorem rel1_11_ok : evB zAlg t11 rel1_11 = t11 ^ rel1_11.length := by
  simp [rel1_11, evB, zAlg]
  linear_combination (-1 : ℝ) * t11_rel

noncomputable def A1_11 : Alg := polyExt zAlg rel1_11 t11 tI11 t11_in rel1_11_ok

def rel2_11 : List (List ℤ) := [[], [-1, 0, 4]]

theorem rel2_11_ok : evB A1_11 u11 rel2_11 = u11 ^ rel2_11.length := by
  simp [rel2_11, evB, A1_11, polyExt, zAlg]
  linear_combination (-1 : ℝ) * u11_sq

noncomputable def A2_11 : Alg := polyExt A1_11 rel2_11 u11 uI11 u11_in rel2_11_ok

/-- `x^6 = Σ r_i x^i`, `r_i ∈ Z[t]` (`a_5(x) = 0` modulo the quintic), big-endian in `x`, then in `t` (length 5) -/
def rel3_11 : List (List (List ℤ)) :=
  [[[0, 0, 0, -6, 6]], [[0, 0, -15, 25, -10]], [[0, -20, 40, -24, 8]], [[-15, 30, -18, 15, -9]], [[16, -28, -6, 6, 8]], [[-6, 9, 6, -5, -3]]]

def xl11 : ℚ := 717378011163260969693572257807973074217 / 10000000000000000000000000000000000000000
def xu11 : ℚ := 717378011163260969693572257807973074218 / 10000000000000000000000000000000000000000

theorem x11_exists : ∃ x : ℝ, (xl11 : ℝ) ≤ x ∧ x ≤ (xu11 : ℝ) ∧ evB A2_11 x rel3_11 = x ^ rel3_11.length :=
  exists_root_rel A2_11 rel3_11 xl11 xu11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def x11 : ℝ := Classical.choose x11_exists

theorem x11_ge : (xl11 : ℝ) ≤ x11 := (Classical.choose_spec x11_exists).1
theorem x11_le : x11 ≤ (xu11 : ℝ) := (Classical.choose_spec x11_exists).2.1
theorem x11_rel : evB A2_11 x11 rel3_11 = x11 ^ rel3_11.length := (Classical.choose_spec x11_exists).2.2

def xI11 : IV := (xl11, xu11)

theorem x11_in : InIV xI11 x11 := ⟨x11_ge, x11_le⟩

theorem x11_pos : 0 < x11 := by
  have := x11_ge
  have h : (0 : ℝ) < (xl11 : ℝ) := by simp only [xl11, Rat.cast_div, Rat.cast_ofNat]; norm_num
  linarith

noncomputable def TW11 : Alg := polyExt A2_11 rel3_11 x11 xI11 x11_in x11_rel

def tG11 : List (List (List ℤ)) := [[[1, 0]]]
def sG11 : List (List (List ℤ)) := [[[1], []]]
def xG11 : List (List (List ℤ)) := [[[1]], []]

theorem ev_t11 : TW11.ev tG11 = t11 := by
  simp [tG11, TW11, A2_11, A1_11, polyExt, evB, zAlg]

theorem ev_s11 : TW11.ev sG11 = u11 := by
  simp [sG11, TW11, A2_11, A1_11, polyExt, evB, zAlg]

theorem ev_x11 : TW11.ev xG11 = x11 := by
  simp [xG11, TW11, A2_11, A1_11, polyExt, evB, zAlg]

/-- the context for `n = 11` over the lazy algebra -/
noncomputable def ctx11 : Ctx (fastAlg TW11) (2 * Real.pi / ((11 : ℕ) : ℝ)) where
  tE := lift TW11 tG11
  sE := lift TW11 sG11
  xE := lift TW11 xG11
  ev_t := by
    show TW11.ev tG11 = _
    rw [ev_t11]; rfl
  ev_s := by
    show TW11.ev sG11 = _
    rw [ev_s11]; rfl
  hα0 := a11_pos
  hα1 := a11_lt_half
  x_pos := by
    show 0 < TW11.ev xG11
    rw [ev_x11]; exact x11_pos

end Erdos634.Draft.Wk73
