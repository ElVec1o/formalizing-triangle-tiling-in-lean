import Mathlib

/-!
# Beeson TT-II (arXiv 1206.2230), Lemma 14: the printed final step is `0 = 0` in a quadratic field

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.2230 Section 7.2, Lemma 14), Beeson-Rosu, Laczkovich, Zhang, Herdt, Rosu, Paliy.

Printed proof: `n a + j b + k c = 0` (`a/c = s`, `b/c = 1 - s^2`) gives `j != 0` (else `s` rational) and `s^2 = u s + v` with `u, v` rational.
The area equation `N a b = X Y` divided by `c^2` is `N s (1 - s^2) = (p s + d (1 - s^2) + e)(g s + m (1 - s^2) + f)`.  "Replace `s^2` by a term linear in `s`:
`s` satisfies a linear equation over `Q`.  Hence `s` is rational."

* `tt2_l14_reduce`: the exact linear equation `A s + B = 0` that results (explicit `A, B`).
* `tt2_l14_two_conditions`: for IRRATIONAL `s`, the printed route gives only `A = 0` and `B = 0` (two rational equations), not a contradiction.
* `tt2_l14_step_trivial_witness`: with `s = sqrt 19 - 4` (irrational, `0 < s < 1`, `s^2 = -8 s + 3`, i.e. `-8 a + b + 2 c = 0` for `a = s, b = 1 - s^2, c = 1`) and
  `(p, d, e, g, m, f) = (1, 2, 1, 3, 4, 3)`, `N = 75` (all of `e, f >= 1`, the Lemma 9 constraint), the area equation HOLDS, so the linear equation is `0 = 0`
  and the printed step "hence `s` is rational" yields nothing.  This does NOT refute Lemma 14 (no tiling is claimed; other rows of (18) and the geometry are not
  used): it shows the printed proof does not close, and that the true content of that step is `tt2_l14_two_conditions`.
-/

namespace Erdos634.Draft.BeesonOther1206M2

theorem tt2_l14_reduce (s u v N p d e g m f : ℝ) (hs : s ^ 2 = u * s + v)
    (area : N * (s * (1 - s ^ 2)) = (p * s + d * (1 - s ^ 2) + e) * (g * s + m * (1 - s ^ 2) + f)) :
    ((p - d * u) * (m * (1 - v) + f) + (d * (1 - v) + e) * (g - m * u) + (p - d * u) * (g - m * u) * u - N * (1 - v - u ^ 2)) * s
      + ((d * (1 - v) + e) * (m * (1 - v) + f) + (p - d * u) * (g - m * u) * v + N * u * v) = 0 := by
  have h3 : s ^ 3 = (u ^ 2 + v) * s + u * v := by linear_combination (s + u) * hs
  have hP : p * s + d * (1 - s ^ 2) + e = (p - d * u) * s + (d * (1 - v) + e) := by linear_combination (-d) * hs
  have hQ : g * s + m * (1 - s ^ 2) + f = (g - m * u) * s + (m * (1 - v) + f) := by linear_combination (-m) * hs
  rw [hP, hQ] at area
  linear_combination (-1) * area + (-((p - d * u) * (g - m * u))) * hs + (-N) * h3

theorem tt2_l14_two_conditions (u v : ℚ) (N p d e g m f : ℕ) (s : ℝ) (hirr : Irrational s) (hs : s ^ 2 = u * s + v)
    (area : (N : ℝ) * (s * (1 - s ^ 2)) = (p * s + d * (1 - s ^ 2) + e) * (g * s + m * (1 - s ^ 2) + f)) :
    ((p - d * u) * (m * (1 - v) + f) + (d * (1 - v) + e) * (g - m * u) + (p - d * u) * (g - m * u) * u - N * (1 - v - u ^ 2) : ℚ) = 0 ∧
    ((d * (1 - v) + e) * (m * (1 - v) + f) + (p - d * u) * (g - m * u) * v + N * u * v : ℚ) = 0 := by
  have h := tt2_l14_reduce s u v N p d e g m f (by exact_mod_cast hs) area
  set A : ℚ := ((p - d * u) * (m * (1 - v) + f) + (d * (1 - v) + e) * (g - m * u) + (p - d * u) * (g - m * u) * u - N * (1 - v - u ^ 2) : ℚ) with hA
  set B : ℚ := ((d * (1 - v) + e) * (m * (1 - v) + f) + (p - d * u) * (g - m * u) * v + N * u * v : ℚ) with hB
  have h' : (A : ℝ) * s + (B : ℝ) = 0 := by rw [hA, hB]; push_cast; linear_combination h
  by_cases hA0 : A = 0
  · refine ⟨hA0, ?_⟩
    rw [hA0] at h'; simp at h'; exact_mod_cast h'
  · exfalso
    apply hirr
    refine ⟨-B / A, ?_⟩
    have : (A : ℝ) ≠ 0 := by exact_mod_cast hA0
    push_cast
    field_simp
    linarith

#print axioms tt2_l14_two_conditions

/-- The step "hence `s` is rational" is `0 = 0` here: `s = sqrt 19 - 4`, `N = 75`, `(p,d,e,g,m,f) = (1,2,1,3,4,3)`. -/
theorem tt2_l14_step_trivial_witness :
    ∃ s : ℝ, Irrational s ∧ 0 < s ∧ s < 1 ∧ s ^ 2 = -8 * s + 3 ∧ -8 * s + (1 - s ^ 2) + 2 * 1 = 0 ∧
      ((75 : ℕ) : ℝ) * (s * (1 - s ^ 2)) =
        (((1 : ℕ) : ℝ) * s + ((2 : ℕ) : ℝ) * (1 - s ^ 2) + ((1 : ℕ) : ℝ)) *
          (((3 : ℕ) : ℝ) * s + ((4 : ℕ) : ℝ) * (1 - s ^ 2) + ((3 : ℕ) : ℝ)) := by
  have h19 : Real.sqrt 19 ^ 2 = 19 := Real.sq_sqrt (by norm_num)
  have hlo : (4 : ℝ) < Real.sqrt 19 := by
    rw [show (4 : ℝ) = Real.sqrt 16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : Real.sqrt 19 < 4.5 := by nlinarith [Real.sqrt_nonneg 19]
  have hirr : Irrational (Real.sqrt 19) := by
    have := Nat.Prime.irrational_sqrt (p := 19) (by norm_num)
    simpa using this
  refine ⟨Real.sqrt 19 - 4, ?_, by linarith, by linarith, by nlinarith, by nlinarith, ?_⟩
  · simpa using hirr.sub_natCast 4
  · push_cast
    nlinarith

#print axioms tt2_l14_step_trivial_witness

end Erdos634.Draft.BeesonOther1206M2
