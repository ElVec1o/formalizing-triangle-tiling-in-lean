import Erdos634.Draft.Wk73C
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Wk73G: the minimal-polynomial relation of `2 cos(2π/n)` for odd `n`: `1 + Σ_{j=1}^{m} 2 cos(jα) = 0`, `n = 2m + 1`, `α = 2π/n`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) (Thm 2; the numbers `2 cos(2π/n)` are the algebraic data of the constructions); the telescoping proof is standard.
`chebV t j` is the Chebyshev-type polynomial value (`V_0 = 2`, `V_1 = t`, `V_{j+2} = t V_{j+1} - V_j`), `chebV (2 cos α) j = 2 cos(jα)`.
`sum_chebV_odd m : Σ_{j=1}^{m} chebV (2 cos α) j = -1` for `α = 2π/(2m+1)`.  For each odd `n` the relation `Ψ_n(t)·E(t) = 1 + Σ_{j=1}^m V_j(t)` then gives `Ψ_n(t) = 0` as soon as `E(t) ≠ 0`.
-/

namespace Erdos634.Draft.Wk73

noncomputable def chebV (t : ℝ) : ℕ → ℝ
  | 0 => 2
  | 1 => t
  | (j + 2) => t * chebV t (j + 1) - chebV t j

theorem cos_rec (α : ℝ) (j : ℕ) :
    Real.cos (((j + 1 + 1 : ℕ) : ℝ) * α) + Real.cos ((j : ℝ) * α) = 2 * Real.cos α * Real.cos (((j + 1 : ℕ) : ℝ) * α) := by
  have e1 : (((j + 1 + 1 : ℕ) : ℝ) * α) = ((j + 1 : ℕ) : ℝ) * α + α := by push_cast; ring
  have e2 : ((j : ℝ) * α) = ((j + 1 : ℕ) : ℝ) * α - α := by push_cast; ring
  rw [e1, e2, Real.cos_add, Real.cos_sub]; ring

theorem chebV_cos (α : ℝ) (j : ℕ) :
    chebV (2 * Real.cos α) j = 2 * Real.cos ((j : ℝ) * α) ∧
    chebV (2 * Real.cos α) (j + 1) = 2 * Real.cos (((j + 1 : ℕ) : ℝ) * α) := by
  induction j with
  | zero => simp [chebV]
  | succ j ih =>
    refine ⟨ih.2, ?_⟩
    show 2 * Real.cos α * chebV (2 * Real.cos α) (j + 1) - chebV (2 * Real.cos α) j = _
    rw [ih.1, ih.2]
    have h := cos_rec α j
    linear_combination (-2 : ℝ) * h

theorem chebV_eq (α : ℝ) (j : ℕ) : chebV (2 * Real.cos α) j = 2 * Real.cos ((j : ℝ) * α) := (chebV_cos α j).1

theorem sin_half_sum (α : ℝ) (m : ℕ) :
    2 * Real.sin (α / 2) * (∑ j ∈ Finset.range m, 2 * Real.cos (((j + 1 : ℕ) : ℝ) * α)) =
      2 * Real.sin (((2 * (m : ℝ) + 1) / 2) * α) - 2 * Real.sin (α / 2) := by
  induction m with
  | zero =>
    have e0 : ((2 * ((0 : ℕ) : ℝ) + 1) / 2) * α = α / 2 := by push_cast; ring
    rw [Finset.sum_range_zero, mul_zero, e0]; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have e1 : ((2 * ((m + 1 : ℕ) : ℝ) + 1) / 2) * α = ((m + 1 : ℕ) : ℝ) * α + α / 2 := by push_cast; ring
    have e2 : ((2 * (m : ℝ) + 1) / 2) * α = ((m + 1 : ℕ) : ℝ) * α - α / 2 := by push_cast; ring
    rw [e1, e2, Real.sin_add, Real.sin_sub]
    ring

theorem sum_chebV_odd (m : ℕ) (hm1 : 1 ≤ m) :
    ∑ j ∈ Finset.range m, chebV (2 * Real.cos (2 * Real.pi / (2 * (m : ℝ) + 1))) (j + 1) = -1 := by
  set α : ℝ := 2 * Real.pi / (2 * (m : ℝ) + 1) with hα
  have hm : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have hpos : 0 < Real.sin (α / 2) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · rw [hα]; positivity
    · rw [hα]
      have : 2 * Real.pi / (2 * (m : ℝ) + 1) / 2 = Real.pi / (2 * (m : ℝ) + 1) := by ring
      rw [this, div_lt_iff₀ hm]
      have h1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm1
      nlinarith [Real.pi_pos, h1]
  have hπ : ((2 * (m : ℝ) + 1) / 2) * α = Real.pi := by
    rw [hα]; field_simp
  have key := sin_half_sum α m
  rw [hπ, Real.sin_pi] at key
  have hsum : ∑ j ∈ Finset.range m, 2 * Real.cos (((j + 1 : ℕ) : ℝ) * α) = -1 := by
    have h2 : 2 * Real.sin (α / 2) * ((∑ j ∈ Finset.range m, 2 * Real.cos (((j + 1 : ℕ) : ℝ) * α)) + 1) = 0 := by
      linarith
    rcases mul_eq_zero.mp h2 with h | h
    · linarith
    · linarith
  rw [← hsum]
  exact Finset.sum_congr rfl (fun j _ => chebV_eq α (j + 1))

end Erdos634.Draft.Wk73
