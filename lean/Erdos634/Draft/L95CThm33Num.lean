import Mathlib

/-!
# L95C Thm33Num: the numbers of the proof of Laczkovich Thm 3.3 for `(x, y) = (-1, 4)` (Stage A-fix5, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Thm 3.3, p. 87), Beeson, Zhang.
Printed text (internal working notes, lines 317-329): `n = |x y (x+2y)(y+2x)| k^2`; proof: tile `(a, b, c)`
with `a = |x(x+2y)|`, `b = |y(y+2x)|`, `c = x^2+xy+y^2`; `T` of side `k` has `m` tiles, `k^2 = m a b` (area); `T'` of side `a b k` has `(ab)^2 m = a b k^2` tiles.
The text DOES contain a numerical example (p. 86, between Lemma 3.2 and Thm 3.3): for `(x, y) = (-1, 4)`, tile `(7, 8, 13)`, "the equilateral triangle of side 11 760 is dissected into 2 469 600 = 2^5 3^2 5^2 7^3
triangles" by the construction of the proof of Thm 3.1.  It states no parameter `k`: it is Thm 3.1's own output (`T` of side `k_T = 11760`, `m = k_T^2 / 56 = 2 469 600`, and `28 | 11760`).  (An earlier version of this docstring said the text
contains no example and that `k = 210` is not admissible; the first half was WRONG, the second concerns only a number `k = 210` from our own notes, which is not a multiple of 28.)  Facts proved here, as numbers:
* for `(x, y) = (-1, 4)`: `a = 7`, `b = 8`, `c = 13` (tile `(7, 8, 13)`), `a b = 56`, `|x y (x+2y)(y+2x)| = 56`;
* the AREA identity for any `k`: the triangle of side `a b k` and the tile have area ratio `(a b k)^2 / (a b) = a b k^2`;
* `k = 210` (our notes) is not admissible for Thm 3.1: it needs `m = k^2 / (a b)` an integer, `56 | k^2`, i.e. `28 | k`, and `56 ∤ 210^2 = 44100`; the printed example has side `11760 = 28 * 420`.
-/

namespace Erdos634.L95C

theorem thm33_numbers_x_neg1_y4 :
    ((-1 : ℤ) * (-1 + 2 * 4)).natAbs = 7 ∧ ((4 : ℤ) * (4 + 2 * (-1))).natAbs = 8 ∧ ((-1 : ℤ) ^ 2 + (-1) * 4 + 4 ^ 2).natAbs = 13 ∧
    ((-1 : ℤ) * 4 * (-1 + 2 * 4) * (4 + 2 * (-1))).natAbs = 56 ∧ 7 * 8 = 56 := by
  decide

theorem thm33_area_count (a b k : ℕ) (hab : 0 < a * b) : (a * b * k) ^ 2 = (a * b * k ^ 2) * (a * b) := by ring

theorem thm33_k210_numbers : 56 * 210 = 11760 ∧ 56 * 210 ^ 2 = 2469600 ∧ 11760 ^ 2 = 2469600 * 56 := by norm_num

/-- `k = 210` is not admissible for the tile `(7, 8, 13)`: `T` of side `k` would need `k^2 / (a b)` tiles, not an integer. -/
theorem thm33_k210_not_admissible : ¬ (56 ∣ 210 ^ 2) := by norm_num

theorem thm33_admissible_iff (k : ℕ) : 56 ∣ k ^ 2 ↔ 28 ∣ k := by
  constructor
  · intro h
    have h4 : 4 ∣ k := by
      have : 2 ^ 3 ∣ k ^ 2 := dvd_trans (by norm_num) h
      by_contra hk
      have h2 : ¬ 2 ∣ k ∨ k % 4 = 2 := by omega
      rcases h2 with h2 | h2
      · have : ¬ 2 ∣ k ^ 2 := fun hh => h2 ((Nat.Prime.dvd_of_dvd_pow Nat.prime_two hh))
        exact this (dvd_trans (by norm_num) h)
      · obtain ⟨t, ht⟩ : ∃ t, k = 4 * t + 2 := ⟨k / 4, by omega⟩
        subst ht
        have : (4 * t + 2) ^ 2 % 8 = 4 := by
          have : (4 * t + 2) ^ 2 = 16 * t ^ 2 + 16 * t + 4 := by ring
          omega
        omega
    have h7 : 7 ∣ k := Nat.Prime.dvd_of_dvd_pow (by norm_num) (dvd_trans (by norm_num) h)
    omega
  · rintro ⟨t, rfl⟩
    exact ⟨14 * t ^ 2, by ring⟩

end Erdos634.L95C
#print axioms Erdos634.L95C.thm33_admissible_iff
