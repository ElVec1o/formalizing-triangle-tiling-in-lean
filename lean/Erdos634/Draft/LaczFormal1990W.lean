import Mathlib
import Erdos634.Draft.LaczFormal1990T

open Erdos634.Laczkovich.L1990T

/-!
# Laczkovich, DCG 48 (2012), Lemma 3.9 (B4), part W: arithmetic for the second triple `(pi/4, pi/3, 5pi/12)`

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 3.9), Beeson-Zhang.
`sqrt2_not_mem_closure_sqrt3` (`sqrt 2` is not in `Q(sqrt 3)`) and `triple2_key`: the nine area cases
`(n s_j)(n' s_j') = N s_0 s_2 sqrt3 / 4` (`j, j'` any of the three types, `s_0 = (sqrt3-1) s_2`, `s_1 = (sqrt2(3-sqrt3)/2) s_2`) are impossible.
-/

namespace Erdos634.Laczkovich.L1990W

theorem irr_sqrt3 : Irrational (Real.sqrt 3) := by
  have := Nat.Prime.irrational_sqrt (p := 3) (by norm_num)
  simpa using this

theorem sq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
theorem sq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)

/-- `x + y √3 = 0` with `x y` integers-casts of naturals combos: helper over ℚ. -/
theorem lin3 {x y : ℚ} (h : (x : ℝ) + y * Real.sqrt 3 = 0) : x = 0 ∧ y = 0 := rat_irr irr_sqrt3 h

/-- `√2 (√3 - 1)` is irrational: not equal to a rational. -/
theorem sqrt2_mul_ne_rat (q : ℚ) : Real.sqrt 2 * (Real.sqrt 3 - 1) ≠ q := by
  intro h
  have h1 : (Real.sqrt 2 * (Real.sqrt 3 - 1)) ^ 2 = 8 - 4 * Real.sqrt 3 := by
    have e : (Real.sqrt 2 * (Real.sqrt 3 - 1)) ^ 2 = 2 * (3 - 2 * Real.sqrt 3 + 1) := by
      nlinarith [sq2, sq3]
    rw [e]; ring
  rw [h] at h1
  have : ((-(q ^ 2) + 8 : ℚ) : ℝ) + ((-4 : ℚ) : ℝ) * Real.sqrt 3 = 0 := by push_cast; linarith
  have := (lin3 this).2
  norm_num at this

theorem sqrt2_ne_rat (q : ℚ) : Real.sqrt 2 ≠ q := fun h => irrational_sqrt_two ⟨q, h.symm⟩


theorem triple2_key (n n' N : ℕ) (hn : 0 < n) (hn' : 0 < n') (hN : 0 < N) (j j' : Fin 3)
    (key : (n : ℝ) * (n' : ℝ) * (![Real.sqrt 3 - 1, Real.sqrt 2 * (3 - Real.sqrt 3) / 2, 1] : Fin 3 → ℝ) j *
      (![Real.sqrt 3 - 1, Real.sqrt 2 * (3 - Real.sqrt 3) / 2, 1] : Fin 3 → ℝ) j' =
      N * ((Real.sqrt 3 - 1) * Real.sqrt 3 / 4)) : False := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0' : (0 : ℝ) < n' := by exact_mod_cast hn'
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hnn : (0 : ℝ) < n * n' := mul_pos hn0 hn0'
  have s3 := sq3
  have s2 := sq2
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h3gt : 1 < Real.sqrt 3 := by nlinarith
  have h3lt : Real.sqrt 3 < 2 := by nlinarith
  fin_cases j <;> fin_cases j' <;> simp at key
  · -- (0,0)
    have h : ((4 * (n * n') - 3 * N / 4 : ℚ) : ℝ) + ((-2 * (n * n') + N / 4 : ℚ) : ℝ) * Real.sqrt 3 = 0 := by
      push_cast; nlinarith [key]
    obtain ⟨e1, e2⟩ := lin3 h
    have f1 : (4 * ((n : ℚ) * n') - 3 * N / 4) = 0 := e1
    have f2 : (-2 * ((n : ℚ) * n') + N / 4) = 0 := e2
    have : (0 : ℚ) < n * n' := by exact_mod_cast hnn
    linarith
  · -- (0,1)
    have h1 : Real.sqrt 2 * (Real.sqrt 3 - 1) = ((N : ℚ) / (2 * (n * n')) : ℚ) := by
      push_cast
      have h3 : 0 < 3 - Real.sqrt 3 := by linarith
      field_simp
      have := key
      nlinarith [mul_pos h3 hnn, mul_pos h3 hN0]
    exact sqrt2_mul_ne_rat _ h1
  · -- (0,2)
    have h : ((-(n * n') - 3 * N / 4 : ℚ) : ℝ) + ((n * n' + N / 4 : ℚ) : ℝ) * Real.sqrt 3 = 0 := by
      push_cast; nlinarith [key]
    obtain ⟨e1, e2⟩ := lin3 h
    have f1 : (-((n : ℚ) * n') - 3 * N / 4) = 0 := e1
    have : (0 : ℚ) < n * n' := by exact_mod_cast hnn
    have : (0 : ℚ) < N := by exact_mod_cast hN0
    linarith
  · -- (1,0)
    have h1 : Real.sqrt 2 * (Real.sqrt 3 - 1) = ((N : ℚ) / (2 * (n * n')) : ℚ) := by
      push_cast
      have h3 : 0 < 3 - Real.sqrt 3 := by linarith
      field_simp
      have := key
      nlinarith [mul_pos h3 hnn, mul_pos h3 hN0]
    exact sqrt2_mul_ne_rat _ h1
  · -- (1,1)
    have e : (Real.sqrt 2 * (3 - Real.sqrt 3) / 2) * (Real.sqrt 2 * (3 - Real.sqrt 3) / 2) = 6 - 3 * Real.sqrt 3 := by
      linear_combination ((9 - 6 * Real.sqrt 3 + Real.sqrt 3 * Real.sqrt 3) / 4) * s2 + (1 / 2) * s3
    have key' : ((n : ℝ) * n') * (6 - 3 * Real.sqrt 3) = N * ((Real.sqrt 3 - 1) * Real.sqrt 3 / 4) := by
      have := congrArg (fun t => ((n : ℝ) * n') * t) e
      simp only at this
      linear_combination key - this
    have h : ((6 * (n * n') - 3 * N / 4 : ℚ) : ℝ) + ((-3 * (n * n') + N / 4 : ℚ) : ℝ) * Real.sqrt 3 = 0 := by
      push_cast; nlinarith [key']
    obtain ⟨e1, e2⟩ := lin3 h
    have f1 : (6 * ((n : ℚ) * n') - 3 * N / 4) = 0 := e1
    have f2 : (-3 * ((n : ℚ) * n') + N / 4) = 0 := e2
    have : (0 : ℚ) < n * n' := by exact_mod_cast hnn
    linarith
  · -- (1,2)
    have h1 : Real.sqrt 2 = ((N : ℚ) / (2 * (n * n')) : ℚ) := by
      push_cast
      have h3 : 0 < 3 - Real.sqrt 3 := by linarith
      field_simp
      nlinarith [mul_pos h3 hnn, mul_pos h3 hN0]
    exact sqrt2_ne_rat _ h1
  · -- (2,0)
    have h : ((-(n * n') - 3 * N / 4 : ℚ) : ℝ) + ((n * n' + N / 4 : ℚ) : ℝ) * Real.sqrt 3 = 0 := by
      push_cast; nlinarith [key]
    obtain ⟨e1, e2⟩ := lin3 h
    have f1 : (-((n : ℚ) * n') - 3 * N / 4) = 0 := e1
    have : (0 : ℚ) < n * n' := by exact_mod_cast hnn
    have : (0 : ℚ) < N := by exact_mod_cast hN0
    linarith
  · -- (2,1)
    have h1 : Real.sqrt 2 = ((N : ℚ) / (2 * (n * n')) : ℚ) := by
      push_cast
      have h3 : 0 < 3 - Real.sqrt 3 := by linarith
      field_simp
      nlinarith [mul_pos h3 hnn, mul_pos h3 hN0]
    exact sqrt2_ne_rat _ h1
  · -- (2,2)
    have h : ((n * n' - 3 * N / 4 : ℚ) : ℝ) + ((N / 4 : ℚ) : ℝ) * Real.sqrt 3 = 0 := by
      push_cast; linear_combination key + ((N : ℝ) / 4) * s3
    obtain ⟨e1, e2⟩ := lin3 h
    have : (0 : ℚ) < N := by exact_mod_cast hN0
    have f2 : (N : ℚ) / 4 = 0 := e2
    linarith


theorem not_sq6 : ¬ IsSquare 6 := by
  rintro ⟨r, hr⟩
  have : r ≤ 3 := by nlinarith
  interval_cases r <;> omega

theorem irr_sqrt6 : Irrational (Real.sqrt 6) := by
  have := irrational_sqrt_natCast_iff.mpr not_sq6
  simpa using this

/-- `√2 ∉ ℚ(√3)`. -/
theorem sqrt2_not_mem_closure_sqrt3 : Real.sqrt 2 ∉ (Subfield.closure {Real.sqrt 3} : Subfield ℝ) := by
  intro h
  have hirr : Irrational (Real.sqrt (3 : ℕ)) := by simpa using irr_sqrt3
  have h' : Real.sqrt 2 ∈ (Subfield.closure {Real.sqrt (3:ℕ)} : Subfield ℝ).carrier := by
    have e : ((3:ℕ):ℝ) = 3 := by norm_num
    rw [e]; exact h
  obtain ⟨p, q, hpq⟩ := closure_sqrt_le 3 hirr h'
  have e3 : Real.sqrt ((3 : ℕ) : ℝ) = Real.sqrt 3 := by norm_num
  rw [e3] at hpq
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := sq2
  have h1 : (((p ^ 2 + 3 * q ^ 2 - 2 : ℚ)) : ℝ) + ((2 * p * q : ℚ) : ℝ) * Real.sqrt 3 = 0 := by
    push_cast
    have : (p + q * Real.sqrt 3 : ℝ) * (p + q * Real.sqrt 3) = 2 := by rw [← hpq]; exact hsq
    nlinarith [sq3]
  obtain ⟨e1, e2⟩ := lin3 h1
  have hpq0 : p = 0 ∨ q = 0 := by
    have : p * q = 0 := by linarith
    exact mul_eq_zero.mp this
  rcases hpq0 with rfl | rfl
  · -- 3 q^2 = 2
    have h3 : ((3 * q : ℚ) : ℝ) ^ 2 = 6 := by
      push_cast
      have : (3 : ℝ) * (q : ℝ) ^ 2 = 2 := by exact_mod_cast (by linarith : (3 : ℚ) * q ^ 2 = 2)
      nlinarith
    have hirr6 : Irrational (Real.sqrt 6) := irr_sqrt6
    apply hirr6
    refine ⟨|3 * q|, ?_⟩
    rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, h3]
  · have h3 : ((p : ℚ) : ℝ) ^ 2 = 2 := by
      have : (p : ℚ) ^ 2 = 2 := by linarith
      exact_mod_cast this
    exact irrational_sqrt_two ⟨|p|, by rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, h3]⟩

end Erdos634.Laczkovich.L1990W
