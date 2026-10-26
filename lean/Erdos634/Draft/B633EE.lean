import Mathlib
import Erdos634.Draft.B633ED

/-!
# B633EE: E21 (Prop 21 of Beeson-Laczkovich-Zhang) by 2-isogeny descent on `E_{18,-27} : y^2 = x (x^2 + 18x - 27)` (partner `E_{-36,432}`)

NOTE, UNAUDITED.  Credit: Beeson-Laczkovich-Zhang (Prop 21), work item `E19_22_PROOFS_2026-10-26` (PROOFS.md CT21), Fermat, Euler, Mordell, Cassels.
The refined bound `g | 108` of the gcd `g = gcd(n, 2ek)` (the hand-only step of ATTACKS.md) is proved here by the 2-adic / 3-adic / other-prime analysis.
-/

namespace Erdos634.Draft.B633EE
open Erdos634.Draft.B633EA Erdos634.Draft.B633EB Erdos634.Draft.B633EC Erdos634.Draft.B633ED

theorem not_dvd_prime_of_coprime {M e : ℤ} (h : IsCoprime M e) (q : ℤ) (hq : ¬ IsUnit q) : ¬ (q ∣ M ∧ q ∣ e) := by
  rintro ⟨h1, h2⟩
  exact hq (h.isUnit_of_dvd' h1 h2)

theorem p_dvd_small {p i j : ℕ} (hp : p.Prime) (h : p ∣ 2 ^ i * 3 ^ j) : p = 2 ∨ p = 3 := by
  rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h1
  · left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h1)
  · right; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h1)

theorem zmod8_kill (m e : ℤ) (hg : ¬ (2 ∣ m ∧ 2 ∣ e)) : ¬ (8 : ℤ) ∣ m ^ 2 + 27 * e ^ 4 := by
  intro h
  have key : ∀ m e : ZMod 8, ¬ (2 ∣ m.val ∧ 2 ∣ e.val) → m ^ 2 + 27 * e ^ 4 ≠ 0 := by decide +kernel
  refine key (m : ZMod 8) (e : ZMod 8) ?_ ?_
  · rintro ⟨h1, h2⟩
    apply hg
    have a1 := ZMod.val_intCast (n := 8) m
    have a2 := ZMod.val_intCast (n := 8) e
    constructor <;> omega
  · have := (ZMod.intCast_zmod_eq_zero_iff_dvd (m ^ 2 + 27 * e ^ 4) 8).mpr h
    push_cast at this
    exact this

theorem zmod81_kill (m e : ℤ) (hg : ¬ (3 ∣ m ∧ 3 ∣ e)) : ¬ (81 : ℤ) ∣ m ^ 2 + 27 * e ^ 4 := by
  intro h
  have key : ∀ m e : ZMod 81, ¬ (3 ∣ m.val ∧ 3 ∣ e.val) → m ^ 2 + 27 * e ^ 4 ≠ 0 := by decide +kernel
  refine key (m : ZMod 81) (e : ZMod 81) ?_ ?_
  · rintro ⟨h1, h2⟩
    apply hg
    have a1 := ZMod.val_intCast (n := 81) m
    have a2 := ZMod.val_intCast (n := 81) e
    constructor <;> omega
  · have := (ZMod.intCast_zmod_eq_zero_iff_dvd (m ^ 2 + 27 * e ^ 4) 81).mpr h
    push_cast at this
    exact this

theorem g21 (m e k : ℤ) (he : e ≠ 0) (hcop : IsCoprime m e)
    (hk : k ^ 2 = m * (m ^ 2 + 18 * m * e ^ 2 + (-27) * e ^ 4)) :
    Int.gcd (m ^ 2 - (-27) * e ^ 4) (2 * e * k) ∣ 108 := by
  set n : ℤ := m ^ 2 - (-27) * e ^ 4 with hn
  have hn' : n = m ^ 2 + 27 * e ^ 4 := by rw [hn]; ring
  set g : ℕ := Int.gcd n (2 * e * k) with hg
  have hgn : (g : ℤ) ∣ n := Int.gcd_dvd_left _ _
  have hgf : (g : ℤ) ∣ 2 * e * k := Int.gcd_dvd_right _ _
  have hne : IsCoprime n e := by
    have : n = m ^ 2 + e * (27 * e ^ 3) := by rw [hn']; ring
    rw [this]; exact hcop.pow_left.add_mul_left_left _
  have hge : IsCoprime (g : ℤ) e := hne.of_isCoprime_of_dvd_left hgn
  have hg2k : (g : ℤ) ∣ 2 * k := by
    have : (g : ℤ) ∣ 2 * k * e := by
      have e1 : 2 * k * e = 2 * e * k := by ring
      rw [e1]; exact hgf
    exact hge.dvd_of_dvd_mul_right this
  have hnpos : 0 < n := by rw [hn']; positivity
  have hg0 : g ≠ 0 := (Int.gcd_pos_of_ne_zero_left _ hnpos.ne').ne'
  -- (P) only the primes 2 and 3 divide g
  have hP : ∀ p : ℕ, p.Prime → p ∣ g → p = 2 ∨ p = 3 := by
    intro p hp hpg
    by_contra hcon
    push Not at hcon
    obtain ⟨hc2, hc3⟩ := hcon
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpgZ : (p : ℤ) ∣ (g : ℤ) := Int.natCast_dvd_natCast.mpr hpg
    have hpn : (p : ℤ) ∣ n := hpgZ.trans hgn
    have hp2k : (p : ℤ) ∣ 2 * k := hpgZ.trans hg2k
    have hsmall : ∀ (c i j : ℕ), c = 2 ^ i * 3 ^ j → (p : ℤ) ∣ (c : ℤ) → False := by
      intro c i j hc h
      have := Int.natCast_dvd_natCast.mp h
      rw [hc] at this
      rcases p_dvd_small hp this with h2 | h2
      · exact hc2 h2
      · exact hc3 h2
    have hpk : (p : ℤ) ∣ k := by
      rcases hpZ.dvd_or_dvd hp2k with h | h
      · exact (hsmall 2 1 0 (by norm_num) (by exact_mod_cast h)).elim
      · exact h
    have hpe : ¬ (p : ℤ) ∣ e := by
      intro h
      have := hge.isUnit_of_dvd' hpgZ h
      rw [Int.isUnit_iff] at this
      have := hp.two_le
      omega
    have hpk2 : (p : ℤ) ∣ m * (m ^ 2 + 18 * m * e ^ 2 + (-27) * e ^ 4) := by
      rw [← hk]; exact dvd_pow hpk (by norm_num)
    rcases hpZ.dvd_or_dvd hpk2 with hpm | hpn1
    · have h27 : (p : ℤ) ∣ 27 * e ^ 4 := by
        have : 27 * e ^ 4 = n - m ^ 2 := by rw [hn']; ring
        rw [this]; exact dvd_sub hpn (dvd_pow hpm two_ne_zero)
      rcases hpZ.dvd_or_dvd h27 with h | h
      · exact hsmall 27 0 3 (by norm_num) (by exact_mod_cast h)
      · exact hpe (hpZ.dvd_of_dvd_pow h)
    · have h18 : (p : ℤ) ∣ 18 * e ^ 2 * (3 * e ^ 2 - m) := by
        have : 18 * e ^ 2 * (3 * e ^ 2 - m) = n - (m ^ 2 + 18 * m * e ^ 2 + (-27) * e ^ 4) := by rw [hn']; ring
        rw [this]; exact dvd_sub hpn hpn1
      rcases hpZ.dvd_or_dvd h18 with h | h
      · rcases hpZ.dvd_or_dvd h with h' | h'
        · exact hsmall 18 1 2 (by norm_num) (by exact_mod_cast h')
        · exact hpe (hpZ.dvd_of_dvd_pow h')
      · have h36 : (p : ℤ) ∣ 36 * e ^ 4 := by
          have : 36 * e ^ 4 = n - (m - 3 * e ^ 2) * (m + 3 * e ^ 2) := by rw [hn']; ring
          rw [this]
          exact dvd_sub hpn (dvd_mul_of_dvd_left (by have := dvd_neg.mpr h; simpa using this) _)
        rcases hpZ.dvd_or_dvd h36 with h' | h'
        · exact hsmall 36 2 2 (by norm_num) (by exact_mod_cast h')
        · exact hpe (hpZ.dvd_of_dvd_pow h')
  have hQ : ¬ 2 ^ 3 ∣ g := by
    intro h
    have h8 : (8 : ℤ) ∣ m ^ 2 + 27 * e ^ 4 := by
      rw [← hn']
      have := (Int.natCast_dvd_natCast.mpr h).trans hgn
      simpa using this
    exact zmod8_kill m e (not_dvd_prime_of_coprime hcop 2 (by rw [Int.isUnit_iff]; omega)) h8
  have hR : ¬ 3 ^ 4 ∣ g := by
    intro h
    have h81 : (81 : ℤ) ∣ m ^ 2 + 27 * e ^ 4 := by
      rw [← hn']
      have := (Int.natCast_dvd_natCast.mpr h).trans hgn
      simpa using this
    exact zmod81_kill m e (not_dvd_prime_of_coprime hcop 3 (by rw [Int.isUnit_iff]; omega)) h81
  have hfac : g.factorization ≤ (108 : ℕ).factorization := by
    intro p
    by_cases hp : p.Prime
    · by_cases hpg : p ∣ g
      · rcases hP p hp hpg with rfl | rfl
        · have h1 : g.factorization 2 < 3 := by
            by_contra hh; push Not at hh
            exact hQ ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hg0).mpr hh)
          have h2 : 2 ≤ (108 : ℕ).factorization 2 :=
            (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by norm_num)).mp (by norm_num : 2 ^ 2 ∣ 108)
          omega
        · have h1 : g.factorization 3 < 4 := by
            by_contra hh; push Not at hh
            exact hR ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hg0).mpr hh)
          have h2 : 3 ≤ (108 : ℕ).factorization 3 :=
            (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by norm_num)).mp (by norm_num : 3 ^ 3 ∣ 108)
          omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hpg]; exact Nat.zero_le _
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact (Nat.factorization_le_iff_dvd hg0 (by norm_num)).mp hfac

/-! ### kills mod 16 -/

theorem kill21_m1 (M e N : ℤ) (hg : ¬ (2 ∣ M ∧ 2 ∣ e)) : N ^ 2 ≠ -M ^ 4 + 18 * M ^ 2 * e ^ 2 + 27 * e ^ 4 := by
  intro h
  have key : ∀ M e N : ZMod 16, ¬ (2 ∣ M.val ∧ 2 ∣ e.val) → N ^ 2 ≠ -M ^ 4 + 18 * M ^ 2 * e ^ 2 + 27 * e ^ 4 := by decide +kernel
  refine key (M : ZMod 16) (e : ZMod 16) (N : ZMod 16) ?_ ?_
  · rintro ⟨h1, h2⟩
    apply hg
    have a1 := ZMod.val_intCast (n := 16) M
    have a2 := ZMod.val_intCast (n := 16) e
    constructor <;> omega
  · have := congrArg (Int.cast : ℤ → ZMod 16) h
    push_cast at this
    exact this

theorem kill21_3 (M e N : ℤ) (hg : ¬ (2 ∣ M ∧ 2 ∣ e)) : N ^ 2 ≠ 3 * M ^ 4 + 18 * M ^ 2 * e ^ 2 - 9 * e ^ 4 := by
  intro h
  have key : ∀ M e N : ZMod 16, ¬ (2 ∣ M.val ∧ 2 ∣ e.val) → N ^ 2 ≠ 3 * M ^ 4 + 18 * M ^ 2 * e ^ 2 - 9 * e ^ 4 := by decide +kernel
  refine key (M : ZMod 16) (e : ZMod 16) (N : ZMod 16) ?_ ?_
  · rintro ⟨h1, h2⟩
    apply hg
    have a1 := ZMod.val_intCast (n := 16) M
    have a2 := ZMod.val_intCast (n := 16) e
    constructor <;> omega
  · have := congrArg (Int.cast : ℤ → ZMod 16) h
    push_cast at this
    exact this

theorem kill21_2 (M e N : ℤ) (hg : ¬ 2 ∣ e → True) (he : ¬ 2 ∣ e) : N ^ 2 ≠ 2 * M ^ 4 - 36 * M ^ 2 * e ^ 2 + 216 * e ^ 4 := by
  intro h
  have key : ∀ M e N : ZMod 16, ¬ 2 ∣ e.val → N ^ 2 ≠ 2 * M ^ 4 - 36 * M ^ 2 * e ^ 2 + 216 * e ^ 4 := by decide +kernel
  refine key (M : ZMod 16) (e : ZMod 16) (N : ZMod 16) ?_ ?_
  · intro h2
    apply he
    have a2 := ZMod.val_intCast (n := 16) e
    omega
  · have := congrArg (Int.cast : ℤ → ZMod 16) h
    push_cast at this
    exact this

theorem kill21_6 (M e N : ℤ) (he : ¬ 2 ∣ e) : N ^ 2 ≠ 6 * M ^ 4 - 36 * M ^ 2 * e ^ 2 + 72 * e ^ 4 := by
  intro h
  have key : ∀ M e N : ZMod 16, ¬ 2 ∣ e.val → N ^ 2 ≠ 6 * M ^ 4 - 36 * M ^ 2 * e ^ 2 + 72 * e ^ 4 := by decide +kernel
  refine key (M : ZMod 16) (e : ZMod 16) (N : ZMod 16) ?_ ?_
  · intro h2
    apply he
    have a2 := ZMod.val_intCast (n := 16) e
    omega
  · have := congrArg (Int.cast : ℤ → ZMod 16) h
    push_cast at this
    exact this

theorem not_dvd2_of_coprime2 {e : ℤ} (h : IsCoprime 2 e) : ¬ 2 ∣ e := by
  intro h2
  have := h.isUnit_of_dvd' (dvd_refl (2 : ℤ)) h2
  rw [Int.isUnit_iff] at this
  omega

theorem not_dvd2_of_coprime6 {e : ℤ} (h : IsCoprime 6 e) : ¬ 2 ∣ e := by
  intro h2
  have := h.isUnit_of_dvd' (by norm_num : (2 : ℤ) ∣ 6) h2
  rw [Int.isUnit_iff] at this
  omega

theorem not_dvd2_of_coprime_pair {M e : ℤ} (h : IsCoprime M e) : ¬ (2 ∣ M ∧ 2 ∣ e) := by
  rintro ⟨h1, h2⟩
  have := h.isUnit_of_dvd' h1 h2
  rw [Int.isUnit_iff] at this
  omega

theorem d_cases27 (d b1 : ℤ) (hsq : Squarefree d) (h : (-27 : ℤ) = d * b1) : d = 1 ∨ d = -1 ∨ d = 3 ∨ d = -3 := by
  have h1 : d ∣ -27 := ⟨b1, h⟩
  have h2 : d.natAbs ∣ 27 := by simpa using Int.natAbs_dvd_natAbs.mpr h1
  have h3 : Squarefree d.natAbs := Int.squarefree_natAbs.mpr hsq
  have key : ∀ n ∈ Nat.divisors 27, Squarefree n → n = 1 ∨ n = 3 := by decide +kernel
  have := key d.natAbs (Nat.mem_divisors.mpr ⟨h2, by norm_num⟩) h3
  omega

theorem d_cases432 (d b1 : ℤ) (hsq : Squarefree d) (h : (432 : ℤ) = d * b1) :
    d = 1 ∨ d = -1 ∨ d = 2 ∨ d = -2 ∨ d = 3 ∨ d = -3 ∨ d = 6 ∨ d = -6 := by
  have h1 : d ∣ 432 := ⟨b1, h⟩
  have h2 : d.natAbs ∣ 432 := by simpa using Int.natAbs_dvd_natAbs.mpr h1
  have h3 : Squarefree d.natAbs := Int.squarefree_natAbs.mpr hsq
  have key : ∀ n ∈ Nat.divisors 432, Squarefree n → n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 6 := by decide +kernel
  have := key d.natAbs (Nat.mem_divisors.mpr ⟨h2, by norm_num⟩) h3
  omega

theorem class_E21 (x y : ℚ) (h : OnC 18 (-27) x y) (hx : x ≠ 0) :
    ∃ y1 ξ : ℚ, ξ ≠ 0 ∧ OnC 18 (-27) (ξ ^ 2) y1 ∧ Hh (ξ ^ 2) ≤ 27 * Hh x := by
  obtain ⟨m, k, e, he, hcop, hxe, hye, hk⟩ := lowest_terms 18 (-27) x y hx h
  have hcopZ : IsCoprime m (e : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcop)
  have hm : m ≠ 0 := by intro h0; apply hx; rw [hxe, h0]; simp
  have heq : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  obtain ⟨d, M, N, b1, hsq, hmd, hM, hb, hcd, hN⟩ := class_decomp 18 (-27) m e k (by norm_num) hcopZ hm hk
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM
  have hHx : Hh x = max m.natAbs (e ^ 2) := by rw [hxe]; exact Hh_pt m e he hcop
  rcases d_cases27 d b1 hsq hb with rfl | rfl | rfl | rfl
  · have hxx : ((M : ℚ) / e) ^ 2 = x := by rw [hxe, hmd]; push_cast; field_simp
    refine ⟨y, (M : ℚ) / e, div_ne_zero hMq heq, by rw [hxx]; exact h, ?_⟩
    rw [hxx]; omega
  · exfalso
    have hb1 : b1 = 27 := by linarith
    subst hb1
    exact kill21_m1 M e N (not_dvd2_of_coprime_pair (coprimeM hcopZ hmd)) (by rw [hN]; ring)
  · exfalso
    have hb1 : b1 = -9 := by linarith
    subst hb1
    exact kill21_3 M e N (not_dvd2_of_coprime_pair (coprimeM hcopZ hmd)) (by rw [hN]; ring)
  · have hb1 : b1 = 9 := by linarith
    subst hb1
    have hmq : (m : ℚ) = -3 * (M : ℚ) ^ 2 := by rw [hmd]; push_cast; ring
    have hxx : ((3 * (e : ℚ)) / M) ^ 2 = -27 / x := by rw [hxe, hmq]; field_simp; ring
    have hP := trans_zero 18 (-27) x y hx h
    refine ⟨-(-27 : ℤ) * y / x ^ 2, (3 * (e : ℚ)) / M, div_ne_zero (mul_ne_zero (by norm_num) heq) hMq, ?_, ?_⟩
    · rw [hxx]; push_cast at hP ⊢; exact hP
    · rw [hxx]
      have hfr : (-27 : ℚ) / x = (((-27 * ((e ^ 2 : ℕ) : ℤ)) : ℤ) : ℚ) / (m : ℚ) := by
        rw [hxe]; push_cast; field_simp
      rw [hfr, hHx]
      have := hh_frac (-27 * ((e ^ 2 : ℕ) : ℤ)) m m e 27 he hcop hm (by generalize e ^ 2 = E2; omega) (by generalize e ^ 2 = E2; omega)
      rw [Hh_pt m e he hcop] at this
      exact this

theorem class_E21' (x y : ℚ) (h : OnC (-36) 432 x y) (hx : x ≠ 0) :
    ∃ η Y : ℚ, η ≠ 0 ∧ OnC (-36) 432 (η ^ 2) Y ∧ (Y / (2 * η ^ 2)) ^ 2 = (y / (2 * x)) ^ 2 := by
  obtain ⟨m, k, e, he, hcop, hxe, hye, hk⟩ := lowest_terms (-36) 432 x y hx h
  have hcopZ : IsCoprime m (e : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcop)
  have hm : m ≠ 0 := by intro h0; apply hx; rw [hxe, h0]; simp
  have heq : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  obtain ⟨d, M, N, b1, hsq, hmd, hM, hb, hcd, hN⟩ := class_decomp (-36) 432 m e k (by norm_num) hcopZ hm hk
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM
  have hM4 : 0 < M ^ 4 := by positivity
  have hX1 : 0 ≤ M ^ 2 * (e : ℤ) ^ 2 := by positivity
  have hX2 : 0 ≤ (e : ℤ) ^ 4 := by positivity
  rcases d_cases432 d b1 hsq hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hxx : ((M : ℚ) / e) ^ 2 = x := by rw [hxe, hmd]; push_cast; field_simp
    exact ⟨(M : ℚ) / e, y, div_ne_zero hMq heq, by rw [hxx]; exact h, by rw [hxx]⟩
  · exfalso
    have hb1 : b1 = -432 := by linarith
    subst hb1
    nlinarith [sq_nonneg N]
  · exfalso
    have hb1 : b1 = 216 := by linarith
    subst hb1
    exact kill21_2 M e N (fun _ => trivial) (not_dvd2_of_coprime2 hcd) (by rw [hN]; ring)
  · exfalso
    have hb1 : b1 = -216 := by linarith
    subst hb1
    nlinarith [sq_nonneg N]
  · have hb1 : b1 = 144 := by linarith
    subst hb1
    have hmq : (m : ℚ) = 3 * (M : ℚ) ^ 2 := by rw [hmd]; push_cast; ring
    have hη2 : (12 * (e : ℚ) / M) ^ 2 = 432 / x := by rw [hxe, hmq]; field_simp; ring
    have hP := trans_zero (-36) 432 x y hx h
    refine ⟨12 * (e : ℚ) / M, -432 * y / x ^ 2, div_ne_zero (mul_ne_zero (by norm_num) heq) hMq, ?_, ?_⟩
    · rw [hη2]; push_cast at hP ⊢; exact hP
    · rw [hη2]; field_simp
  · exfalso
    have hb1 : b1 = -144 := by linarith
    subst hb1
    nlinarith [sq_nonneg N]
  · exfalso
    have hb1 : b1 = 72 := by linarith
    subst hb1
    exact kill21_6 M e N (not_dvd2_of_coprime6 hcd) (by rw [hN]; ring)
  · exfalso
    have hb1 : b1 = -72 := by linarith
    subst hb1
    nlinarith [sq_nonneg N]

theorem census21_table : ∀ e ∈ Finset.Icc (1 : ℕ) 8, ∀ m ∈ Finset.Icc (-68 : ℤ) 68, m ≠ 0 → Nat.Coprime m.natAbs e →
    Int.sqrt (m * (m ^ 2 + 18 * m * (e : ℤ) ^ 2 + (-27) * (e : ℤ) ^ 4)) * Int.sqrt (m * (m ^ 2 + 18 * m * (e : ℤ) ^ 2 + (-27) * (e : ℤ) ^ 4)) =
      m * (m ^ 2 + 18 * m * (e : ℤ) ^ 2 + (-27) * (e : ℤ) ^ 4) → False := by
  decide +kernel

theorem census21 (x y : ℚ) (h : OnC 18 (-27) x y) (hx : x ≠ 0) (hH : Hh x ≤ 68) : False := by
  obtain ⟨m, k, e, he, hcop, hxe, hye, hk⟩ := lowest_terms 18 (-27) x y hx h
  have hm : m ≠ 0 := by intro h0; apply hx; rw [hxe, h0]; simp
  have hHx : Hh x = max m.natAbs (e ^ 2) := by rw [hxe]; exact Hh_pt m e he hcop
  rw [hHx] at hH
  have h1 : m.natAbs ≤ 68 := le_trans (le_max_left _ _) hH
  have h2 : e ^ 2 ≤ 68 := le_trans (le_max_right _ _) hH
  have he8 : e ≤ 8 := by nlinarith
  have hsq : Int.sqrt (m * (m ^ 2 + 18 * m * (e : ℤ) ^ 2 + (-27) * (e : ℤ) ^ 4)) *
      Int.sqrt (m * (m ^ 2 + 18 * m * (e : ℤ) ^ 2 + (-27) * (e : ℤ) ^ 4)) =
      m * (m ^ 2 + 18 * m * (e : ℤ) ^ 2 + (-27) * (e : ℤ) ^ 4) := by
    rw [← hk, show k ^ 2 = k * k by ring, Int.sqrt_eq]
    have := Int.natAbs_mul_self' k
    exact_mod_cast this
  exact census21_table e (Finset.mem_Icc.mpr ⟨he, he8⟩) m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hm hcop hsq

theorem root21 (x : ℚ) (h : OnC 18 (-27) x 0) (hx : x ≠ 0) : False := by
  unfold OnC at h
  push_cast at h
  have h1 : (x + 9) ^ 2 = 108 := by
    have : x * (x ^ 2 + 18 * x - 27) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hx
    · linarith
  have : IsSquare (108 : ℚ) := ⟨x + 9, by rw [← sq]; exact h1.symm⟩
  have h2 : IsSquare ((108 : ℕ) : ℚ) := by exact_mod_cast this
  rw [Rat.isSquare_natCast_iff] at h2
  revert h2; decide +kernel

theorem hF21 : ∀ (m k : ℤ) (e : ℕ), 0 < e → Nat.Coprime m.natAbs e → m ≠ 0 → k ≠ 0 →
    k ^ 2 = m * (m ^ 2 + 18 * m * (e : ℤ) ^ 2 + (-27) * (e : ℤ) ^ 4) →
    1 * (max m.natAbs (e ^ 2)) ^ 4 ≤ 1 * max ((m ^ 2 - (-27) * (e : ℤ) ^ 4).natAbs ^ 2) ((2 * (e : ℤ) * k).natAbs ^ 2) := by
  intro m k e he hcop hm hk0 hk
  have hn : (m ^ 2 - (-27) * (e : ℤ) ^ 4).natAbs = m.natAbs ^ 2 + 27 * e ^ 4 := by
    have : (m ^ 2 - (-27) * (e : ℤ) ^ 4) = ((m.natAbs ^ 2 + 27 * e ^ 4 : ℕ) : ℤ) := by
      push_cast; rw [sq_abs]; ring
    rw [this, Int.natAbs_natCast]
  rw [hn, one_mul, one_mul]
  refine le_trans ?_ (le_max_left _ _)
  generalize m.natAbs = A
  rcases le_total A (e ^ 2) with h | h
  · rw [max_eq_right h]
    nlinarith [Nat.zero_le (A ^ 2), Nat.zero_le (e ^ 4)]
  · rw [max_eq_left h]
    nlinarith [Nat.zero_le (A ^ 2), Nat.zero_le (e ^ 4)]

theorem step21 (x y : ℚ) (h : OnC 18 (-27) x y) (hx : x ≠ 0) (hy : y ≠ 0) (hB : 68 < Hh x) :
    ∃ xQ yQ : ℚ, OnC 18 (-27) xQ yQ ∧ xQ ≠ 0 ∧ yQ ≠ 0 ∧ Hh xQ < Hh x := by
  obtain ⟨y1, ξ, hξ, hP1, hH1⟩ := class_E21 x y h hx
  have hE' : ∀ x' y' : ℚ, OnC (-2 * 18) (18 ^ 2 - 4 * (-27)) x' y' → x' ≠ 0 →
      ∃ η Y : ℚ, η ≠ 0 ∧ OnC (-2 * 18) (18 ^ 2 - 4 * (-27)) (η ^ 2) Y ∧ (Y / (2 * η ^ 2)) ^ 2 = (y' / (2 * x')) ^ 2 := by
    intro x' y' h' hne
    have e1 : (-2 * 18 : ℤ) = -36 := by norm_num
    have e2 : (18 ^ 2 - 4 * (-27) : ℤ) = 432 := by norm_num
    rw [e1, e2] at h' ⊢
    exact class_E21' x' y' h' hne
  obtain ⟨xQ, yQ, hQ, hxQ, hyQ, hd⟩ := step_generic 18 (-27) (by norm_num) (by norm_num) y1 ξ hξ hP1 hE'
  have hsz := size_step_G 18 (-27) (by norm_num) 108 (by norm_num)
    (fun m k e he hc hk => g21 m e k (by exact_mod_cast he.ne') hc hk) 1 1 hF21 xQ yQ (ξ ^ 2) hQ hxQ hyQ hd
  refine ⟨xQ, yQ, hQ, hxQ, hyQ, ?_⟩
  by_contra hlt
  push Not at hlt
  have hHx : Hh x ^ 4 ≤ Hh xQ ^ 4 := Nat.pow_le_pow_left hlt 4
  have h3 : Hh x ^ 4 ≤ 108 ^ 2 * (27 * Hh x) := by
    calc Hh x ^ 4 ≤ Hh xQ ^ 4 := hHx
      _ = 1 * Hh xQ ^ 4 := (one_mul _).symm
      _ ≤ 1 * 108 ^ 2 * Hh (ξ ^ 2) := hsz
      _ ≤ 1 * 108 ^ 2 * (27 * Hh x) := Nat.mul_le_mul_left _ hH1
      _ = 108 ^ 2 * (27 * Hh x) := by ring
  have h4 : 69 ^ 3 ≤ Hh x ^ 3 := Nat.pow_le_pow_left hB 3
  have h5 : Hh x ^ 4 = Hh x * Hh x ^ 3 := by ring
  nlinarith [Nat.zero_le (Hh x)]

theorem CT21 : ∀ x y : ℚ, OnC 18 (-27) x y → x ≠ 0 → False := by
  intro x y h hx
  have := descent 18 (-27) (∅ : Set ℚ) 68 (fun x y h hx hH => (census21 x y h hx hH).elim)
    (fun x h hx => (root21 x h hx).elim)
    (fun x y h hx hy hnot hB => by
      obtain ⟨xQ, yQ, hQ, hxQ, hyQ, hlt⟩ := step21 x y h hx hy hB
      exact ⟨xQ, yQ, hQ, hxQ, hyQ, by simp, hlt⟩) x y h hx
  exact this

/-- **E21** (Prop 21 of Beeson-Laczkovich-Zhang) exactly as in `B633ND.E21`. -/
theorem E21_proved : ∀ t s : ℚ, t ≠ 1 → t ≠ -1 / 3 → (2 / 3) * ((3 * t ^ 2 - 1) / ((3 * t + 1) * (t - 1))) ≠ s ^ 2 := by
  intro t s h1 h2 heq
  have hv : t - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hu : 3 * t + 1 ≠ 0 := by
    intro h; apply h2; linarith
  have hs2 : s ^ 2 * ((3 * t + 1) * (t - 1)) = (2 / 3) * (3 * t ^ 2 - 1) := by
    rw [← heq]; field_simp
  have hP : OnC 18 (-27) (3 * (3 * t + 1) / (t - 1)) (18 * s * (3 * t + 1) / (t - 1)) := by
    unfold OnC
    push_cast
    have key : (18 * s * (3 * t + 1) / (t - 1)) ^ 2 - ((3 * (3 * t + 1) / (t - 1)) ^ 3 + 18 * (3 * (3 * t + 1) / (t - 1)) ^ 2 +
        (-27) * (3 * (3 * t + 1) / (t - 1))) =
        (324 * (3 * t + 1) / (t - 1) ^ 3) * (s ^ 2 * ((3 * t + 1) * (t - 1)) - (2 / 3) * (3 * t ^ 2 - 1)) := by
      field_simp; ring
    rw [hs2, sub_self, mul_zero] at key
    linarith
  exact CT21 _ _ hP (div_ne_zero (mul_ne_zero (by norm_num) hu) hv)

end Erdos634.Draft.B633EE

#print axioms Erdos634.Draft.B633EE.E21_proved
