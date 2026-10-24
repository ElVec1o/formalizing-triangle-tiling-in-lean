import Mathlib
import Erdos634.Draft.LaczFormal23A
import Erdos634.Draft.KConjField

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 23 (B5), part R: the base angle `pi/4` or `pi/6` (the step (23)-(24))

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), proof of Theorem 23, pp.296-297), Beeson-Zhang.

* `exists_two`: at the origin some label has at least two corners (no angle equal to `pi/2`, so `p + q >= 2`).
* `quarter_A`: if for every admissible `m` (prime to `4n`, `m = 1 mod 4`) one of `r = (a m) mod n`, `n - r` is at most `n/4`, then
  `4a = n` or `6a = n` (via `quarter_frac_lemma` and the lift `KConj.exists_m` of `k` prime to `n` to `m = +-k mod n`).
* `theta_l0`: for such `a` and every admissible `m`, the only value in `{r, n - r}` that is at most `n/4` is `a` itself.
-/

namespace Erdos634.Laczkovich.L23R

open Erdos634.Laczkovich.L23A

theorem exists_two {X : Type*} [Fintype X] (n : ℕ) (A : Fin 3 → ℕ) (cnt : X → Fin 3 → ℕ) (o : X)
    (hA : ∀ l, 0 < A l) (hsum : A 0 + A 1 + A 2 = n) (hnr : ∀ l, 2 * A l ≠ n)
    (ho : 2 * ∑ l, cnt o l * A l = n) : ∃ l0, 2 ≤ cnt o l0 := by
  by_contra hno
  push Not at hno
  rw [Fin.sum_univ_three] at ho
  have h0 : cnt o 0 ≤ 1 := by have := hno 0; omega
  have h1 : cnt o 1 ≤ 1 := by have := hno 1; omega
  have h2 : cnt o 2 ≤ 1 := by have := hno 2; omega
  have e0 := hA 0
  have e1 := hA 1
  have e2 := hA 2
  have n0 := hnr 0
  have n1 := hnr 1
  have n2 := hnr 2
  generalize cnt o 0 = c0 at *
  generalize cnt o 1 = c1 at *
  generalize cnt o 2 = c2 at *
  interval_cases c0 <;> interval_cases c1 <;> interval_cases c2 <;> omega

theorem quarter_A (n a : ℕ) (hn : 0 < n) (ha : 0 < a) (h4 : 4 * a ≤ n)
    (hmul : ∀ m : ℕ, m.Coprime (4 * n) → m % 4 = 1 →
      ∃ t : ℕ, (t = (a * m) % n ∨ t = n - (a * m) % n) ∧ 4 * t ≤ n) :
    4 * a = n ∨ 6 * a = n := by
  apply quarter_frac_lemma n a ha h4
  intro k hk
  rw [Nat.mul_comm k a]
  obtain ⟨m, hm, hm4, hmk⟩ := Erdos634.KConj.exists_m hn (k := (k : ℤ)) (by
    rw [Int.gcd_natCast_natCast]; exact hk)
  obtain ⟨t, ht, ht4⟩ := hmul m hm hm4
  set s' := (a * m) % n with hs'
  set s := (a * k) % n with hs
  have hs'lt : s' < n := Nat.mod_lt _ hn
  have hslt : s < n := Nat.mod_lt _ hn
  have hrel : s' = s ∨ s' + s = n ∨ (s' = 0 ∧ s = 0) := by
    rcases hmk with h | h
    · left
      have h1 : k ≡ m [MOD n] := Nat.modEq_iff_dvd.mpr h
      exact (Nat.ModEq.mul_left a h1).symm
    · right
      have h1 : n ∣ m + k := by exact_mod_cast (by simpa using h : (n : ℤ) ∣ (m : ℤ) + (k : ℤ))
      have h2 : n ∣ a * m + a * k := by
        have : a * m + a * k = a * (m + k) := by ring
        rw [this]; exact Dvd.dvd.mul_left h1 a
      have h3 : (s' + s) % n = 0 := by
        have h4 : (a * m + a * k) % n = ((a * m) % n + (a * k) % n) % n := Nat.add_mod _ _ _
        rw [← h4]; exact Nat.mod_eq_zero_of_dvd h2
      obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h3
      have hc2 : c < 2 := by
        by_contra hh
        push Not at hh
        have : n * 2 ≤ n * c := Nat.mul_le_mul_left n hh
        omega
      interval_cases c
      · right; omega
      · left; omega
  omega

/-- For `a = n/4` or `a = n/6`, the only value of `{r, n - r}`, `r = (a m) mod n`, that is `<= n/4` is `a`. -/
theorem theta_l0 (n a m t : ℕ) (hn : 0 < n) (ha : 0 < a) (h : 4 * a = n ∨ 6 * a = n)
    (hm : m.Coprime (4 * n)) (hm4 : m % 4 = 1)
    (ht : t = (a * m) % n ∨ t = n - (a * m) % n) (ht4 : 4 * t ≤ n) : t = a := by
  rcases h with h | h
  · have e : (a * m) % n = a * (m % 4) := by
      have h' : n = a * 4 := by omega
      rw [h']; exact Nat.mul_mod_mul_left a m 4
    rw [e, hm4] at ht
    omega
  · have e : (a * m) % n = a * (m % 6) := by
      have h' : n = a * 6 := by omega
      rw [h']; exact Nat.mul_mod_mul_left a m 6
    have hm2 : m % 2 = 1 := by omega
    have hm3 : m % 3 ≠ 0 := by
      intro h3
      have h2 : 3 ∣ Nat.gcd m (4 * n) := Nat.dvd_gcd (by omega) (by rw [← h]; exact ⟨8 * a, by ring⟩)
      rw [hm] at h2
      omega
    have h6 : m % 6 = 1 ∨ m % 6 = 5 := by omega
    rw [e] at ht
    rcases h6 with h6 | h6 <;> rw [h6] at ht <;> omega

end Erdos634.Laczkovich.L23R
