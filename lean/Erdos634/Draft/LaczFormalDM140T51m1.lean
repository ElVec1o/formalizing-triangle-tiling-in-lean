import Mathlib
-- Draft/LaczFormalDM140T51m1.lean -- the number-theoretic step of Laczkovich (Discrete Math. 140 (1995)) Thm 5.1 (iii), corner count (3,0).
--   `exists_unit_two_mod_three`: for 3 | m, m >= 42 there is u with 3u <= m, u = 2 (mod 3), gcd(u,m) = 1.
--   The hand argument in the notes uses Breusch's theorem (a prime 2 mod 3 in (m/6, m/3]).  NOT NEEDED: an elementary Euclid-type argument suffices.
--   Suppose every prime q = 2 (3) with 3q <= m divides m.  Q = 2*Q' = product of all of them (2, 5, 11 occur since m >= 42); then 3Q | m so 3Q <= m.
--   W = Q-3 (if Q' = 1 mod 3) resp. Q'-6 (if Q' = 2 mod 3) is = 2 mod 3, prime to Q and <= Q, so has a prime factor p = 2 (3), p prime to Q, 3p <= m: contradiction.
-- NOTE, UNAUDITED.  Standard axioms, no sorry.  Credit: Laczkovich (DM 140 (1995)), Beeson-Zhang (the conjugate condition); Breusch's theorem (1932) is the classical route this replaces.
namespace Erdos634.Draft.LaczFormal4
namespace T51m

theorem exists_prime_two_mod_three : ∀ W : ℕ, W % 3 = 2 → ∃ p, p.Prime ∧ p ∣ W ∧ p % 3 = 2 := by
  intro W
  induction W using Nat.strong_induction_on with
  | _ W ih =>
    intro hW
    have hW1 : W ≠ 1 := by omega
    have hp : (Nat.minFac W).Prime := Nat.minFac_prime hW1
    obtain ⟨r, hr⟩ := Nat.minFac_dvd W
    have hp2 := hp.two_le
    have hrpos : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h; simp at hr; omega
      · exact h
    set p := Nat.minFac W with hpdef
    have hmod : (p * r) % 3 = 2 := by rw [← hr]; exact hW
    have h3 : p % 3 ≠ 0 := by
      intro h0
      have : 3 ∣ p := by omega
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 this
      have h3p : p = 3 := this.symm
      rw [h3p] at hmod
      omega
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h1 | h2
    · have hr2 : r % 3 = 2 := by
        rw [Nat.mul_mod, h1] at hmod; omega
      have hlt : r < W := by
        have : r < p * r := by nlinarith
        omega
      obtain ⟨q, hq, hqd, hq2⟩ := ih r hlt hr2
      exact ⟨q, hq, hqd.trans ⟨p, by rw [hr]; ring⟩, hq2⟩
    · exact ⟨p, hp, ⟨r, hr⟩, h2⟩

theorem exists_unit_two_mod_three {m : ℕ} (h3 : 3 ∣ m) (hm : 42 ≤ m) :
    ∃ u, 3 * u ≤ m ∧ u % 3 = 2 ∧ Nat.Coprime u m := by
  classical
  by_contra hno
  push Not at hno
  set S := (Finset.range (m + 1)).filter (fun q => q.Prime ∧ q % 3 = 2 ∧ 3 * q ≤ m) with hS
  have memS : ∀ q, q ∈ S ↔ q.Prime ∧ q % 3 = 2 ∧ 3 * q ≤ m := by
    intro q
    simp only [hS, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨by omega, h⟩
  have hdvd : ∀ q ∈ S, q ∣ m := by
    intro q hq
    obtain ⟨hp, h2, h3q⟩ := (memS q).1 hq
    by_contra hn
    exact hno q h3q h2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hn)
  have hQm : ∏ q ∈ S, q ∣ m :=
    Finset.prod_primes_dvd m (fun q hq => ((memS q).1 hq).1.prime) hdvd
  have h2S : 2 ∈ S := (memS 2).2 ⟨Nat.prime_two, by norm_num, by omega⟩
  have h11S : 11 ∈ S.erase 2 :=
    Finset.mem_erase.2 ⟨by norm_num, (memS 11).2 ⟨by norm_num, by norm_num, by omega⟩⟩
  set Q' := ∏ q ∈ S.erase 2, q with hQ'
  have hQ : ∏ q ∈ S, q = 2 * Q' := (Finset.mul_prod_erase S (fun q => q) h2S).symm
  have hQ'pos : 0 < Q' := Finset.prod_pos (fun q hq => (((memS q).1 (Finset.mem_of_mem_erase hq)).1).pos)
  have h11 : 11 ∣ Q' := Finset.dvd_prod_of_mem (fun q => q) h11S
  have hQ'11 : 11 ≤ Q' := Nat.le_of_dvd hQ'pos h11
  have hn3 : ¬ 3 ∣ Q' := by
    intro hd
    obtain ⟨a, ha, hda⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff (fun q => q)).1 hd
    obtain ⟨hp, h2, _⟩ := (memS a).1 (Finset.mem_of_mem_erase ha)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 hda
    omega
  have hn2 : ¬ 2 ∣ Q' := by
    intro hd
    obtain ⟨a, ha, hda⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun q => q)).1 hd
    obtain ⟨hp, _, _⟩ := (memS a).1 (Finset.mem_of_mem_erase ha)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hda
    exact (Finset.mem_erase.1 ha).1 this.symm
  have hcop3 : Nat.Coprime 3 (2 * Q') := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro hd
    rcases (Nat.Prime.dvd_mul Nat.prime_three).1 hd with h | h
    · omega
    · exact hn3 h
  have hdiv : 3 * (2 * Q') ∣ m := by
    have := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop3 h3 (hQ ▸ hQm)
    exact this
  have hle : 3 * (2 * Q') ≤ m := Nat.le_of_dvd (by omega) hdiv
  -- the witness W
  have key : ∃ W, W % 3 = 2 ∧ 2 ≤ W ∧ W ≤ 2 * Q' ∧ Nat.Coprime W (2 * Q') := by
    have hm3 : Q' % 3 = 1 ∨ Q' % 3 = 2 := by omega
    have hodd : Q' % 2 = 1 := by omega
    rcases hm3 with h1 | h2
    · exact ⟨2 * Q' - 3, by omega, by omega, by omega,
        (Nat.coprime_self_sub_left (by omega : 3 ≤ 2 * Q')).2 hcop3⟩
    · have c2 : Nat.Coprime 2 Q' := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hn2
      have c3 : Nat.Coprime 3 Q' := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hn3
      have c6 : Nat.Coprime 6 Q' := Nat.Coprime.mul_left (m := 2) (n := 3) c2 c3
      have cW : Nat.Coprime (Q' - 6) Q' := (Nat.coprime_self_sub_left (by omega : 6 ≤ Q')).2 c6
      have cW2 : Nat.Coprime (Q' - 6) 2 := by
        apply Nat.Coprime.symm
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        omega
      exact ⟨Q' - 6, by omega, by omega, by omega, Nat.Coprime.mul_right cW2 cW⟩
  obtain ⟨W, hW3, hW2, hWle, hWc⟩ := key
  obtain ⟨p, hp, hpW, hp3⟩ := exists_prime_two_mod_three W hW3
  have hpleW : p ≤ W := Nat.le_of_dvd (by omega) hpW
  have hpS : p ∈ S := (memS p).2 ⟨hp, hp3, by omega⟩
  have hpQ : p ∣ 2 * Q' := hQ ▸ Finset.dvd_prod_of_mem (fun q => q) hpS
  have h1 : p ∣ Nat.gcd W (2 * Q') := Nat.dvd_gcd hpW hpQ
  rw [hWc] at h1
  exact hp.one_lt.ne' (Nat.dvd_one.1 h1)

end T51m
end Erdos634.Draft.LaczFormal4
