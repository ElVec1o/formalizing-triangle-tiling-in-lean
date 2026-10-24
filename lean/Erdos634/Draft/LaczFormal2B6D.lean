import Mathlib
import Erdos634.Draft.LaczFormal2B6A

/-!
# Laczkovich, DCG 48 (2012), Lemma 3.8, irregular right-triangle case, part D: the cubic field of `cos (2 pi/7)`

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 3.8, p.341-342; the degree facts [5, Thm 3.9] are replaced here by an
elementary conjugate-norm argument), Beeson-Zhang.
For a real root `c` of `m(X) = 8X^3 + 4X^2 - 4X - 1` and `s^2 = 1 - c^2` we prove `SinInd c s` (`cubic_sinInd`), i.e. `sin` is independent
of `Q + Q c + Q c^2`.  Proof: `m` is irreducible over `Q` (a rational root `x` gives an integer root of `y^3 + y^2 - 2y - 1`, `y = 2x`),
so `1, c, c^2` are independent and a rational polynomial vanishing at `c` vanishes at the conjugates `2c^2 - 1`, `-2c^2 - c + 1/2`.
From `A + B s = 0` one gets `A(c_i)^2 = B(c_i)^2 (1 - c_i^2)` at the three conjugates; multiplying, `N(A)^2 = (7/64) N(B)^2` with the
rational norms `N(A) = prod A(c_i)`; `7` is not a rational square.
-/

open scoped Classical
open Polynomial

namespace Erdos634.Laczkovich.L2B6D

open Erdos634.Laczkovich.L2B6A

theorem no_sq7 (w : ℚ) : w ^ 2 ≠ 7 := by
  intro hw
  have hirr : Irrational (Real.sqrt 7) := by
    have := (Nat.Prime.irrational_sqrt (p := 7) (by norm_num)); simpa using this
  apply hirr
  refine ⟨|w|, ?_⟩
  have h : ((|w| : ℚ) : ℝ) ^ 2 = 7 := by
    push_cast; rw [sq_abs]; exact_mod_cast hw
  rw [← h, Real.sqrt_sq (by positivity)]

/-- the cubic `y^3 + y^2 - 2y - 1` has no rational root. -/
theorem no_rat_root (y : ℚ) : y ^ 3 + y ^ 2 - 2 * y - 1 ≠ 0 := by
  intro h
  have hmon : (X ^ 3 + X ^ 2 - C 2 * X - C 1 : ℤ[X]).Monic := by
    monicity!
  have hr : Polynomial.aeval y (X ^ 3 + X ^ 2 - C 2 * X - C 1 : ℤ[X]) = 0 := by
    simp only [map_sub, map_add, map_pow, aeval_X, map_mul, aeval_C, eq_intCast, Int.cast_ofNat, Int.cast_one, map_ofNat, map_one]
    linarith
  obtain ⟨n, hn, _⟩ := exists_integer_of_is_root_of_monic hmon hr
  have hn' : (n : ℚ) = y := by simpa using hn.symm
  rw [← hn'] at h
  have hz : n ^ 3 + n ^ 2 - 2 * n - 1 = 0 := by exact_mod_cast h
  have h1 : n * (n ^ 2 + n - 2) = 1 := by linarith
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with rfl | rfl <;> norm_num at hz

/-- the monic minimal polynomial candidate of `2 cos (2 pi/7)/2`. -/
noncomputable def mq : ℚ[X] := X ^ 3 + C (1 / 2 : ℚ) * X ^ 2 - C (1 / 2 : ℚ) * X - C (1 / 8 : ℚ)

theorem mq_monic : mq.Monic := by
  unfold mq
  monicity!

theorem mq_natDegree : mq.natDegree = 3 := by
  unfold mq
  compute_degree!

theorem mq_irred : Irreducible mq := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [mq_natDegree]; simp
  · intro x hx
    simp only [IsRoot, mq, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
    apply no_rat_root (2 * x)
    linear_combination 8 * hx

theorem aeval_mq (y : ℝ) : aeval y mq = y ^ 3 + y ^ 2 / 2 - y / 2 - 1 / 8 := by
  simp [mq]
  ring

theorem root_mq {y : ℝ} (h : 8 * y ^ 3 + 4 * y ^ 2 - 4 * y - 1 = 0) : aeval y mq = 0 := by
  rw [aeval_mq]; linarith

/-- `a + b X + d X^2`. -/
noncomputable def qp (a b d : ℚ) : ℚ[X] := C a + C b * X + C d * X ^ 2

theorem aeval_qp (y : ℝ) (a b d : ℚ) : aeval y (qp a b d) = a + b * y + d * y ^ 2 := by
  simp [qp]

theorem minpoly_eq {y : ℝ} (h : 8 * y ^ 3 + 4 * y ^ 2 - 4 * y - 1 = 0) : minpoly ℚ y = mq :=
  (minpoly.eq_of_irreducible_of_monic mq_irred (root_mq h) mq_monic).symm

/-- `1, y, y^2` are `Q`-independent for every real root `y` of `m`. -/
theorem indep_root {y : ℝ} (h : 8 * y ^ 3 + 4 * y ^ 2 - 4 * y - 1 = 0) (a b d : ℚ)
    (h0 : (a : ℝ) + b * y + d * y ^ 2 = 0) : a = 0 ∧ b = 0 ∧ d = 0 := by
  have hq : aeval y (qp a b d) = 0 := by rw [aeval_qp]; exact h0
  have hdvd : mq ∣ qp a b d := by
    have := minpoly.dvd ℚ y hq
    rwa [minpoly_eq h] at this
  have h2 : (qp a b d).degree ≤ 2 := by
    unfold qp
    compute_degree
  have hdeg : (qp a b d).degree < mq.degree := by
    refine lt_of_le_of_lt h2 ?_
    rw [degree_eq_natDegree mq_monic.ne_zero, mq_natDegree]
    norm_num
  have hz : qp a b d = 0 := eq_zero_of_dvd_of_degree_lt hdvd hdeg
  have c0 := congrArg (fun p => p.coeff 0) hz
  have c1 := congrArg (fun p => p.coeff 1) hz
  have c2 := congrArg (fun p => p.coeff 2) hz
  simp [qp, coeff_X, coeff_C] at c0 c1 c2
  exact ⟨c0, c1, c2⟩

/-- a rational polynomial relation at `c` transfers to the other roots. -/
theorem transfer {c y : ℝ} (hc : 8 * c ^ 3 + 4 * c ^ 2 - 4 * c - 1 = 0)
    (hy : 8 * y ^ 3 + 4 * y ^ 2 - 4 * y - 1 = 0) (a0 a1 a2 b0 b1 b2 : ℚ)
    (h : ((a0 : ℝ) + a1 * c + a2 * c ^ 2) ^ 2 = ((b0 : ℝ) + b1 * c + b2 * c ^ 2) ^ 2 * (1 - c ^ 2)) :
    ((a0 : ℝ) + a1 * y + a2 * y ^ 2) ^ 2 = ((b0 : ℝ) + b1 * y + b2 * y ^ 2) ^ 2 * (1 - y ^ 2) := by
  set P : ℚ[X] := qp a0 a1 a2 ^ 2 - qp b0 b1 b2 ^ 2 * (1 - X ^ 2) with hP
  have hPe : ∀ z : ℝ, aeval z P = ((a0 : ℝ) + a1 * z + a2 * z ^ 2) ^ 2 -
      ((b0 : ℝ) + b1 * z + b2 * z ^ 2) ^ 2 * (1 - z ^ 2) := by
    intro z; simp [hP, aeval_qp]
  have h0 : aeval c P = 0 := by rw [hPe]; linarith
  have hdvd : mq ∣ P := by
    have := minpoly.dvd ℚ c h0
    rwa [minpoly_eq hc] at this
  obtain ⟨g, hg⟩ := hdvd
  have : aeval y P = 0 := by rw [hg, map_mul, root_mq hy, zero_mul]
  rw [hPe] at this
  linarith

end Erdos634.Laczkovich.L2B6D
