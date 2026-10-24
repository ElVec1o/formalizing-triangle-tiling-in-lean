import Mathlib

/-!
# Beeson map, batch 24c: I-C7.9 (Beeson, arXiv 1206.1974 v7, Corollary 7.9) from the conclusion of Theorem 7.8

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Theorem 7.8, Corollary 7.9, Lemmas 4.1, 4.2), Beeson-Rosu, Zhang,
Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

Printed Theorem 7.8: an isosceles `ABC` `N`-tiled by a right triangle has (i) `N` a square, or (ii) `N` twice a square, or (iii) `N = 6 k^2`,
or (iv) `N` an even sum of squares.  Printed Corollary 7.9: then `N` is not prime, and `N` is not twice a prime `p = 3 (mod 4)` except `N = 6`.

`Thm78Conc` is the disjunction (i)-(iv) (the geometric content of Theorem 7.8 is NOT formalized; its conclusion is the hypothesis here).
* `c79_two_prime`: the printed second part, exactly (`N = 2 p`, `p = 3 mod 4` prime, `Thm78Conc N` gives `N = 6`).
* `c79_prime`: the printed first part holds only for `N != 2`: `Thm78Conc N` and `N` prime give `N = 2`.  PRINTED GAP (appended to
  PRINTED_ISSUES.md): `N = 2` (the altitude splits an isosceles triangle into two congruent right triangles) satisfies Theorem 7.8 (ii) and is prime,
  so "N is not a prime follows immediately from Theorem 7.8" needs `N > 2` (`thm78_two`).
-/

namespace Erdos634.BeesonMap24c

/-- Conclusion (i)-(iv) of printed Theorem 7.8. -/
def Thm78Conc (N : ℕ) : Prop :=
  (∃ k : ℕ, N = k ^ 2) ∨ (∃ k : ℕ, N = 2 * k ^ 2) ∨ (∃ k : ℕ, N = 6 * k ^ 2) ∨
    (Even N ∧ ∃ x y : ℕ, N = x ^ 2 + y ^ 2)

theorem sum_sq_ne_three (u v : ℤ) : (u ^ 2 + v ^ 2) % 4 ≠ 3 := by
  have hu : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 := by omega
  have hv : v % 4 = 0 ∨ v % 4 = 1 ∨ v % 4 = 2 ∨ v % 4 = 3 := by omega
  rcases hu with h | h | h | h <;> rcases hv with h' | h' | h' | h' <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, h, h']

theorem not_prime_sq {N k : ℕ} (h : N = k ^ 2) : ¬ N.Prime := by
  intro hp
  subst h
  have := (Nat.Prime.eq_one_or_self_of_dvd hp k (dvd_pow_self k two_ne_zero))
  rcases this with h1 | h1
  · subst h1; exact absurd hp (by norm_num)
  · rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k <;> exact absurd hp (by norm_num)
    · nlinarith

theorem prime_even {N : ℕ} (hp : N.Prime) (he : 2 ∣ N) : N = 2 :=
  ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp he).symm

/-- Printed Corollary 7.9, first part, with the missing exception `N = 2`. -/
theorem c79_prime {N : ℕ} (h : Thm78Conc N) (hp : N.Prime) : N = 2 := by
  rcases h with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨he, -⟩
  · exact absurd hp (not_prime_sq hk)
  · exact prime_even hp ⟨k ^ 2, hk⟩
  · exact prime_even hp ⟨3 * k ^ 2, by omega⟩
  · exact prime_even hp (even_iff_two_dvd.mp he)

/-- Printed Corollary 7.9, second part: `N = 2p`, `p` prime `= 3 (mod 4)`, `Thm78Conc N` give `N = 6`. -/
theorem c79_two_prime {N p : ℕ} (h : Thm78Conc N) (hp : p.Prime) (hN : N = 2 * p) (h4 : p % 4 = 3) : N = 6 := by
  rcases h with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨-, x, y, hxy⟩
  · exfalso
    have h2 : 2 ∣ k ^ 2 := ⟨p, by omega⟩
    have hk2 : 2 ∣ k := Nat.prime_two.dvd_of_dvd_pow h2
    obtain ⟨m, rfl⟩ := hk2
    have : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
    omega
  · exfalso
    exact not_prime_sq (show p = k ^ 2 by omega) hp
  · have h3 : 3 ∣ p := ⟨k ^ 2, by omega⟩
    have : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3).symm
    omega
  · exfalso
    have hx : x ^ 2 % 2 = x % 2 := by
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [Nat.pow_mod, h]
    have hy : y ^ 2 % 2 = y % 2 := by
      rcases Nat.mod_two_eq_zero_or_one y with h | h <;> simp [Nat.pow_mod, h]
    have hm : x + y = (x + y) / 2 + (x + y) / 2 := by omega
    obtain ⟨m, hm⟩ : ∃ m, x + y = m + m := ⟨(x + y) / 2, hm⟩
    have key : (p : ℤ) = (m : ℤ) ^ 2 + ((x : ℤ) - m) ^ 2 := by
      have h1 : (x : ℤ) + y = m + m := by exact_mod_cast hm
      have h2 : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = 2 * p := by exact_mod_cast (by omega : x ^ 2 + y ^ 2 = 2 * p)
      have hy : (y : ℤ) = 2 * m - x := by linarith
      rw [hy] at h2
      nlinarith
    have := sum_sq_ne_three m ((x : ℤ) - m)
    rw [← key] at this
    omega

/-- Non-vacuity: `N = 2` satisfies the conclusion of Theorem 7.8 (ii) and is prime, so printed Cor 7.9 needs `N > 2`;
`N = 6` is the printed exception. -/
theorem thm78_two : Thm78Conc 2 ∧ Nat.Prime 2 ∧ Thm78Conc 6 ∧ Nat.Prime 3 ∧ 3 % 4 = 3 :=
  ⟨Or.inr (Or.inl ⟨1, by norm_num⟩), Nat.prime_two, Or.inr (Or.inr (Or.inl ⟨1, by norm_num⟩)), Nat.prime_three, by norm_num⟩

end Erdos634.BeesonMap24c
