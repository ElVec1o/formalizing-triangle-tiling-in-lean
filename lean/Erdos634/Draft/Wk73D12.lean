import Erdos634.Draft.Wk73C
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Wk73D12: the number field of the `n = 12` construction: `t = 2 cos(2π/12) = √3`, `u = 2 sin(2π/12) = 1`, `x` a root of the chain closing relation, the tower `TW12`, and the context `ctx12`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Thm 2 (`n >= 9`: "we omit the details"); the chain `C(12, 6)` (7 trapezoids per sector, 84 in all) is OURS (`internal notes`, generator `rs_gen` of `internal notes`).
* `t12 = 2 cos(π/6) = √3` (`t12_sq : t² = 3`), enclosure `10^-45` (proved).
* `u = 2 sin(π/6) = 1` is rational: no extension for `u`.
* `x12`: root in `[xl, xu]` (width `10^-40`) of `x^7 = Σ r_i(t) x^i` (`a_6(x) = 0`, reduced by `t² = 3`), by `exists_root_rel` (IVT, the end tests are kernel-checked rational inequalities).
* `TW12 = polyExt (polyExt zAlg [0,3]) rel3`: elements are lists (in `x`, big-endian) of lists (in `t`, big-endian) of integers.
-/

namespace Erdos634.Draft.Wk73

open Erdos634.Draft.Wk72 Erdos634.Draft.Wk72.PE

noncomputable def a12 : ℝ := 2 * Real.pi / ((12 : ℕ) : ℝ)

theorem a12_eq : a12 = Real.pi / 6 := by unfold a12; push_cast; ring

noncomputable def t12 : ℝ := 2 * Real.cos a12

theorem t12_eq : t12 = Real.sqrt 3 := by unfold t12; rw [a12_eq, Real.cos_pi_div_six]; ring

theorem t12_sq : t12 ^ 2 = 3 := by rw [t12_eq]; exact Real.sq_sqrt (by norm_num)

def tl12 : ℚ := 1732050807568877293527446341505872366942805253 / 1000000000000000000000000000000000000000000000
def tu12 : ℚ := 1732050807568877293527446341505872366942805254 / 1000000000000000000000000000000000000000000000

theorem t12_ge : (tl12 : ℝ) ≤ t12 := by
  rw [t12_eq]
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  simp only [tl12, Rat.cast_div, Rat.cast_ofNat]; norm_num

theorem t12_le : t12 ≤ (tu12 : ℝ) := by
  rw [t12_eq]
  refine Real.sqrt_le_iff.mpr ⟨?_, ?_⟩
  · simp only [tu12, Rat.cast_div, Rat.cast_ofNat]; norm_num
  · simp only [tu12, Rat.cast_div, Rat.cast_ofNat]; norm_num

def tI12 : IV := (tl12, tu12)

theorem t12_in : InIV tI12 t12 := ⟨t12_ge, t12_le⟩

def rel1_12 : List ℤ := [0, 3]

theorem rel1_12_ok : evB zAlg t12 rel1_12 = t12 ^ rel1_12.length := by
  simp [rel1_12, evB, zAlg]
  linear_combination (-1 : ℝ) * t12_sq

noncomputable def A1_12 : Alg := polyExt zAlg rel1_12 t12 tI12 t12_in rel1_12_ok

/-- `x^7 = Σ r_i x^i`, `r_i ∈ Z[t]` (big-endian in `t`): `a_6(x) = 0` modulo `t² = 3` -/
def rel3_12 : List (List ℤ) := [[-7, 7], [36, -78], [-155, 240], [276, -512], [-315, 522], [174, -309], [-42, 73]]

def xl12 : ℚ := 303275566669594963285754286992932455390 / 10000000000000000000000000000000000000000
def xu12 : ℚ := 303275566669594963285754286992932455391 / 10000000000000000000000000000000000000000

theorem x12_exists : ∃ x : ℝ, (xl12 : ℝ) ≤ x ∧ x ≤ (xu12 : ℝ) ∧ evB A1_12 x rel3_12 = x ^ rel3_12.length :=
  exists_root_rel A1_12 rel3_12 xl12 xu12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def x12 : ℝ := Classical.choose x12_exists

theorem x12_ge : (xl12 : ℝ) ≤ x12 := (Classical.choose_spec x12_exists).1
theorem x12_le : x12 ≤ (xu12 : ℝ) := (Classical.choose_spec x12_exists).2.1
theorem x12_rel : evB A1_12 x12 rel3_12 = x12 ^ rel3_12.length := (Classical.choose_spec x12_exists).2.2

def xI12 : IV := (xl12, xu12)

theorem x12_in : InIV xI12 x12 := ⟨x12_ge, x12_le⟩

theorem x12_pos : 0 < x12 := by
  have := x12_ge
  have h : (0 : ℝ) < (xl12 : ℝ) := by simp only [xl12, Rat.cast_div, Rat.cast_ofNat]; norm_num
  linarith

noncomputable def TW12 : Alg := polyExt A1_12 rel3_12 x12 xI12 x12_in x12_rel

/-- generators of the tower: `t`, `1` (this is `s = 2 sin(2π/12)`), `x` -/
def tG12 : List (List ℤ) := [[1, 0]]
def sG12 : List (List ℤ) := [[1]]
def xG12 : List (List ℤ) := [[1], []]

theorem ev_t12 : TW12.ev tG12 = t12 := by
  simp [tG12, TW12, A1_12, polyExt, evB, zAlg]

theorem ev_x12 : TW12.ev xG12 = x12 := by
  simp [xG12, TW12, A1_12, polyExt, evB, zAlg]

theorem ev_one12 : TW12.ev sG12 = 1 := by
  simp [sG12, TW12, A1_12, polyExt, evB, zAlg]

/-- the context for `n = 12` over the lazy algebra: `t = √3`, `s = 2 sin(2π/12) = 1`, `x = x12` -/
noncomputable def ctx12 : Ctx (fastAlg TW12) (2 * Real.pi / ((12 : ℕ) : ℝ)) where
  tE := lift TW12 tG12
  sE := lift TW12 sG12
  xE := lift TW12 xG12
  ev_t := by
    show TW12.ev tG12 = _
    rw [ev_t12]; rfl
  ev_s := by
    show TW12.ev sG12 = _
    have h : (2 * Real.pi / ((12 : ℕ) : ℝ)) = Real.pi / 6 := a12_eq
    rw [ev_one12, h, Real.sin_pi_div_six]; ring
  hα0 := by positivity
  hα1 := by
    have h : (2 * Real.pi / ((12 : ℕ) : ℝ)) = Real.pi / 6 := a12_eq
    rw [h]; linarith [Real.pi_pos]
  x_pos := by
    show 0 < TW12.ev xG12
    rw [ev_x12]; exact x12_pos

end Erdos634.Draft.Wk73
