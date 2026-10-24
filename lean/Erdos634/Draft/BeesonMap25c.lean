import Mathlib
import Erdos634.Draft.BeesonCol5Dmat

/-!
# Beeson map, batch 25c: T-T10 (Beeson arXiv 1206.2229v4, Theorem 10, necessary condition for a `(2 alpha, beta, alpha + beta)` tiling)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229v4, Lemma 32, Theorem 10), Beeson-Rosu, Laczkovich, Paliy.  Formalization debt,
not progress on the /goal outcomes.

Printed Theorem 10: `3 alpha + 2 beta = pi`, `ABC` with angles `(2 alpha, beta, alpha + beta)` is `N`-tiled by a tile with angles `alpha, beta`.  Then
(i) `M^2 + N = 2 K^2` for positive integers `M, K` with `M^2 < N`, where `s = 2 sin(alpha/2) = M/K`; (ii) the squarefree part of `N` is a
product of distinct primes `8n +- 1`, possibly times 2.

`t10_i` and `t10_ii` below are (i) and (ii).  Inputs: the output of the (already formalized) Lemma 32 (`BeesonCol5Dmat.l32`, itself from the
Theorem 1 colour identity and the area identity) in the form `M = mu s`, `N = mu^2 (2 - s^2)`, `s^2 (M^2 + N) = 2 M^2`, `M`, `N` natural numbers,
and `s` RATIONAL (the printed proof opens with "s is rational iff the tile is rational"; tile rationality is Beeson III Theorem 9, `T-T9`,
formalized separately).  PRINTED GAP: the printed proof of (i) says only "K is the square root of a half-integer (not yet known to be an
integer)" and then asserts `K` is a positive integer; integrality of `K` needs rationality of `s` (here proved: a rational `K` with `2 K^2` an integer
is an integer).  `t10_i_wit` witnesses the arithmetic hypotheses of (i) at `(M, N, s) = (3, 41, 3/5)` (conclusion `K = 5`), and `t10_ii_wit` those of (ii) at `N = 41`; these
are arithmetic witnesses only, NOT tied to a real `(2 alpha, beta, alpha + beta)` tiling (none with these data is claimed; the real-angle chain from
`l32` is witnessed separately by `BeesonCol5Dmat.l32_wit`).
-/

namespace Erdos634.Draft.BeesonMap25c

/-- A rational `K` with `2 K^2` an integer is an integer. -/
theorem int_of_two_sq (K : ℚ) (n : ℤ) (h : 2 * K ^ 2 = n) : K.den = 1 := by
  have hnd : (2 : ℚ) * (K.num : ℚ) ^ 2 = (n : ℚ) * (K.den : ℚ) ^ 2 := by
    have key : K * K.den = K.num := Rat.mul_den_eq_num K
    rw [← key, ← h]; ring
  have hZ : 2 * K.num ^ 2 = n * (K.den : ℤ) ^ 2 := by exact_mod_cast hnd
  have hdvd : ((K.den : ℤ)) ^ 2 ∣ 2 * K.num ^ 2 := ⟨n, by rw [hZ]; ring⟩
  have hcop : IsCoprime ((K.den : ℤ) ^ 2) (K.num ^ 2) := by
    apply IsCoprime.pow
    have := K.reduced
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd, Nat.Coprime, Nat.gcd_comm] using this
  have h2 : ((K.den : ℤ)) ^ 2 ∣ 2 := hcop.dvd_of_dvd_mul_right hdvd
  have h3 : (K.den : ℤ) ^ 2 ≤ 2 := Int.le_of_dvd (by norm_num) h2
  have hpos := K.den_pos
  have : K.den ≤ 1 := by
    by_contra hc
    push Not at hc
    have : (2 : ℤ) ≤ K.den := by exact_mod_cast hc
    nlinarith
  omega

/-- **Printed Theorem 10 (i)** (Beeson, 1206.2229v4): from `s^2 (M^2 + N) = 2 M^2`, `s` rational, `0 < M`, `0 < s < 1`: there is a positive integer `K` with
`M^2 + N = 2 K^2`, `M^2 < N` and `s = M / K`. -/
theorem t10_i {M N : ℕ} {s : ℚ} (hM : 0 < M) (hs0 : 0 < s) (hs1 : s < 1) (hid : s ^ 2 * ((M : ℚ) ^ 2 + N) = 2 * (M : ℚ) ^ 2) :
    M ^ 2 < N ∧ ∃ K : ℕ, 0 < K ∧ M ^ 2 + N = 2 * K ^ 2 ∧ s = (M : ℚ) / K := by
  have hMq : (0 : ℚ) < M := by exact_mod_cast hM
  have hlt : (M : ℚ) ^ 2 < N := by
    have : s ^ 2 < 1 := by nlinarith
    nlinarith [sq_nonneg (M : ℚ), sq_pos_of_pos hMq]
  refine ⟨by exact_mod_cast hlt, ?_⟩
  set K : ℚ := (M : ℚ) / s with hK
  have hK2 : 2 * K ^ 2 = ((M ^ 2 + N : ℕ) : ℤ) := by
    have : K ^ 2 = (M : ℚ) ^ 2 / s ^ 2 := by rw [hK, div_pow]
    push_cast
    rw [this]
    field_simp
    linarith
  have hden : K.den = 1 := int_of_two_sq K _ hK2
  have hKpos : 0 < K := by rw [hK]; exact div_pos hMq hs0
  have hKnum : (K.num : ℚ) = K := by
    have := Rat.num_div_den K
    rw [hden] at this
    simpa using this
  have hnumpos : 0 < K.num := by
    have : (0 : ℚ) < K.num := by rw [hKnum]; exact hKpos
    exact_mod_cast this
  refine ⟨K.num.toNat, by omega, ?_, ?_⟩
  · have h1 : ((K.num.toNat : ℕ) : ℤ) = K.num := Int.toNat_of_nonneg hnumpos.le
    have : (2 : ℤ) * K.num ^ 2 = ((M ^ 2 + N : ℕ) : ℤ) := by
      have : (2 : ℚ) * (K.num : ℚ) ^ 2 = ((M ^ 2 + N : ℕ) : ℤ) := by rw [hKnum]; exact hK2
      exact_mod_cast this
    rw [← h1] at this
    exact_mod_cast this.symm
  · have h1 : ((K.num.toNat : ℕ) : ℚ) = K := by
      have : ((K.num.toNat : ℕ) : ℤ) = K.num := Int.toNat_of_nonneg hnumpos.le
      have h2 : (((K.num.toNat : ℕ) : ℤ) : ℚ) = (K.num : ℚ) := by rw [this]
      rw [← hKnum]; exact_mod_cast h2
    rw [h1, hK]
    field_simp

/-- if `p` is a prime `3` or `5 (mod 8)` and `M^2 + N = 2 K^2` with `N > 0`, then `p` divides `N` to an even power. -/
theorem even_val_of_rep {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3 ∨ p % 8 = 5) :
    ∀ (N M K : ℕ), 0 < N → M ^ 2 + N = 2 * K ^ 2 → Even (padicValNat p N) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by rintro rfl; omega
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro M K hN hrep
    by_cases hpN : p ∣ N
    · have hN0 : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).2 hpN
      have e : ((M : ZMod p)) ^ 2 + N = 2 * (K : ZMod p) ^ 2 := by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) hrep
      rw [hN0, add_zero] at e
      have hKp : p ∣ K := by
        by_contra hK
        have hKz : (K : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
        have h2 : (2 : ZMod p) = ((M : ZMod p) / K) * ((M : ZMod p) / K) := by
          rw [← sq, div_pow, e]; field_simp
        have := (ZMod.exists_sq_eq_two_iff hp2).1 ⟨_, h2⟩
        omega
      have hMp : p ∣ M := by
        have hK0 : (K : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff K p).2 hKp
        rw [hK0] at e
        have : (M : ZMod p) ^ 2 = 0 := by simpa using e
        exact (ZMod.natCast_eq_zero_iff M p).1 (pow_eq_zero_iff (by norm_num) |>.1 this)
      have hM2 : p ^ 2 ∣ M ^ 2 := pow_dvd_pow_of_dvd hMp 2
      have hdiv : p ^ 2 ∣ M ^ 2 + N := by
        rw [hrep]; exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hKp 2) 2
      have hdN : p ^ 2 ∣ N := (Nat.dvd_add_right hM2).1 hdiv
      obtain ⟨M', rfl⟩ := hMp
      obtain ⟨K', rfl⟩ := hKp
      obtain ⟨N', rfl⟩ := hdN
      have hp0 : 0 < p ^ 2 := pow_pos hp.pos 2
      have hN'pos : 0 < N' := Nat.pos_of_ne_zero (by rintro rfl; simp at hN)
      have hrep' : M' ^ 2 + N' = 2 * K' ^ 2 := by
        apply Nat.eq_of_mul_eq_mul_left hp0
        have : p ^ 2 * (M' ^ 2 + N') = p ^ 2 * (2 * K' ^ 2) := by
          calc p ^ 2 * (M' ^ 2 + N') = (p * M') ^ 2 + p ^ 2 * N' := by ring
            _ = 2 * (p * K') ^ 2 := hrep
            _ = p ^ 2 * (2 * K' ^ 2) := by ring
        exact this
      have hlt : N' < p ^ 2 * N' := by
        have : 1 < p ^ 2 := by nlinarith [hp.two_le]
        nlinarith
      have ihN := ih N' hlt M' K' hN'pos hrep'
      rw [padicValNat.mul hp0.ne' hN'pos.ne', padicValNat.prime_pow]
      exact even_two.add ihN
    · rw [padicValNat.eq_zero_of_not_dvd hpN]; exact ⟨0, rfl⟩

/-- **Printed Theorem 10 (ii)**: `N = sq * t^2` with `sq` squarefree whose prime factors are `2` or `+-1 (mod 8)`. -/
theorem t10_ii {N M K : ℕ} (hN : 0 < N) (hrep : M ^ 2 + N = 2 * K ^ 2) :
    ∃ sq t : ℕ, Squarefree sq ∧ N = sq * t ^ 2 ∧ ∀ p : ℕ, p.Prime → p ∣ sq → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 7 := by
  obtain ⟨a, b, hab, hsf⟩ := Nat.sq_mul_squarefree N
  refine ⟨a, b, hsf, by rw [← hab]; ring, ?_⟩
  intro p hp hpa
  by_contra hcon
  push Not at hcon
  obtain ⟨h2, h1, h7⟩ := hcon
  haveI : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h h2
    · exact h
  have h8 : p % 8 = 3 ∨ p % 8 = 5 := by omega
  have hev := even_val_of_rep hp h8 N M K hN hrep
  have ha0 : a ≠ 0 := by rintro rfl; simp at hab; omega
  have hb0 : b ≠ 0 := by rintro rfl; simp at hab; omega
  have hv : padicValNat p N = 2 * padicValNat p b + padicValNat p a := by
    rw [← hab, padicValNat.mul (pow_ne_zero 2 hb0) ha0, padicValNat.pow 2 hb0]
  have hv1 : 1 ≤ padicValNat p a := one_le_padicValNat_of_dvd ha0 hpa
  have hv2 : 2 ≤ padicValNat p a := by
    obtain ⟨r, hr⟩ := hev
    omega
  have : p ^ 2 ∣ a := (padicValNat_dvd_iff_le ha0).2 hv2
  have hu := hsf p (by rw [← sq]; exact this)
  exact hp.one_lt.ne' (Nat.isUnit_iff.1 hu)


open Real in
/-- **Printed Theorem 10, parts (i) and (ii), from the Lemma 32 hypotheses**: with the data of `BeesonCol5Dmat.l32` (tile angles/sides, the colour identity
and the area identity), `M`, `N` natural numbers and `s = 2 sin(alpha/2)` rational (tile rational): (i) and (ii). -/
theorem t10 {α β γ a b c X Y Z μ s : ℝ} {M N : ℕ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hs : α + β + γ = π)
    (h3 : 3 * α + 2 * β = π) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hsdef : s = 2 * Real.sin (α / 2))
    (la : a * Real.sin γ = c * Real.sin α) (lb : b * Real.sin γ = c * Real.sin β)
    (hμ : 0 < μ) (hX : X = μ * ((2 - s ^ 2) * a)) (hY : Y = μ * b) (hZ : Z = μ * c)
    (hthm1 : (M : ℝ) * (a + b + c) = X - Y + Z)
    (harea : (N : ℝ) * b * c * Real.sin α = Y * Z * Real.sin (2 * α)) (hrat : ∃ q : ℚ, s = (q : ℝ)) :
    M ^ 2 < N ∧ (∃ K : ℕ, 0 < K ∧ M ^ 2 + N = 2 * K ^ 2 ∧ s = (M : ℝ) / K) ∧
      ∃ sq t : ℕ, Squarefree sq ∧ N = sq * t ^ 2 ∧ ∀ p : ℕ, p.Prime → p ∣ sq → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 7 := by
  obtain ⟨hMs, hNs, hM0, hid⟩ := Erdos634.BeesonCol5Dmat.l32 (M := (M : ℝ)) (N := (N : ℝ)) hα hβ hγ hs h3 ha hb hc hsdef la lb hμ hX hY hZ hthm1 harea
  obtain ⟨q, hq⟩ := hrat
  have hMpos : 0 < M := by exact_mod_cast hM0
  have hs0 : 0 < s := by
    have : 0 < μ * s := by rw [← hMs]; exact hM0
    exact pos_of_mul_pos_right this hμ.le
  have hs1 : s < 1 := by
    have h1 : α / 2 < π / 6 := by linarith
    have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) h1
    rw [show π / 6 = π / 6 from rfl, Real.sin_pi_div_six] at this
    rw [hsdef]; linarith
  have hq0 : 0 < q := by
    have : (0 : ℝ) < q := by rw [← hq]; exact hs0
    exact_mod_cast this
  have hq1 : q < 1 := by
    have : (q : ℝ) < 1 := by rw [← hq]; exact hs1
    exact_mod_cast this
  have hidq : q ^ 2 * ((M : ℚ) ^ 2 + N) = 2 * (M : ℚ) ^ 2 := by
    have : (q : ℝ) ^ 2 * ((M : ℝ) ^ 2 + N) = 2 * (M : ℝ) ^ 2 := by rw [← hq]; exact hid
    exact_mod_cast this
  obtain ⟨hlt, K, hK0, hK, hsK⟩ := t10_i hMpos hq0 hq1 hidq
  have hNpos : 0 < N := by nlinarith [sq_nonneg M, pow_pos hMpos 2]
  refine ⟨hlt, ⟨K, hK0, hK, ?_⟩, t10_ii hNpos hK⟩
  rw [hq, hsK]; push_cast; rfl

/-- witness for (i): `(M, N, s) = (3, 41, 3/5)` gives `K = 5`. -/
theorem t10_i_wit : (3 : ℕ) ^ 2 < 41 ∧ ∃ K : ℕ, 0 < K ∧ 3 ^ 2 + 41 = 2 * K ^ 2 ∧ (3 / 5 : ℚ) = (3 : ℕ) / K :=
  t10_i (M := 3) (N := 41) (s := 3 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- witness for (ii): `N = 41 = 2*5^2 - 3^2`, squarefree part `41 = 1 (mod 8)`. -/
theorem t10_ii_wit : ∃ sq t : ℕ, Squarefree sq ∧ 41 = sq * t ^ 2 ∧ ∀ p : ℕ, p.Prime → p ∣ sq → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 7 :=
  t10_ii (N := 41) (M := 3) (K := 5) (by norm_num) (by norm_num)

end Erdos634.Draft.BeesonMap25c

#print axioms Erdos634.Draft.BeesonMap25c.t10_i
#print axioms Erdos634.Draft.BeesonMap25c.t10
#print axioms Erdos634.Draft.BeesonMap25c.t10_ii
#print axioms Erdos634.Draft.BeesonMap25c.t10_i_wit
#print axioms Erdos634.Draft.BeesonMap25c.t10_ii_wit
