import Mathlib

/-!
# Beeson TT-II (arXiv 1206.2230) Lemma 20, corrected

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.2230 Section 7.3, Lemma 20), Beeson-Rosu, Laczkovich, Zhang, Herdt, Rosu, Paliy.
-/

open Complex Polynomial IntermediateField

namespace Erdos634.Draft.BeesonOther1206L20Corr

theorem natDegree_minpoly_cos (q : ℚ) (h3 : 3 ≤ q.den) :
    (minpoly ℚ (Complex.exp (2 * Real.pi * Complex.I * q) + (Complex.exp (2 * Real.pi * Complex.I * q))⁻¹)).natDegree * 2
      = q.den.totient := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * q) with hζdef
  have hn0 : 0 < q.den := by omega
  haveI : NeZero q.den := ⟨by omega⟩
  have hprim : IsPrimitiveRoot ζ q.den := Complex.isPrimitiveRoot_exp_rat q
  set s : ℂ := ζ + ζ⁻¹ with hs
  have hζint : IsIntegral ℚ ζ := (hprim.isIntegral hn0).tower_top
  have hminζ : minpoly ℚ ζ = Polynomial.cyclotomic q.den ℚ :=
    (hprim.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hn0)).symm
  have hFfin : Module.finrank ℚ (ℚ⟮ζ⟯ : IntermediateField ℚ ℂ) = q.den.totient := by
    rw [IntermediateField.adjoin.finrank hζint, hminζ, Polynomial.natDegree_cyclotomic]
  have hsF : s ∈ (ℚ⟮ζ⟯ : IntermediateField ℚ ℂ) :=
    add_mem (IntermediateField.mem_adjoin_simple_self ℚ ζ)
      (inv_mem (IntermediateField.mem_adjoin_simple_self ℚ ζ))
  have hsint : IsIntegral ℚ s := by
    have : IsIntegral ℚ (s : ℂ) := by
      rw [hs]; exact hζint.add hζint.inv
    exact this
  -- conjugation
  let σ : ℂ ≃ₐ[ℚ] ℂ := (Complex.conjAe).restrictScalars ℚ
  have hσζ : σ ζ = ζ⁻¹ := by
    show (starRingEnd ℂ) ζ = ζ⁻¹
    rw [hζdef, ← Complex.exp_conj, ← Complex.exp_neg]
    congr 1
    simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  have hσs : σ s = s := by
    rw [hs, map_add, hσζ, map_inv₀, hσζ, inv_inv, add_comm]
  have hEfix : ((ℚ⟮s⟯ : IntermediateField ℚ ℂ).toSubalgebra) ≤ AlgHom.equalizer σ.toAlgHom (AlgHom.id ℚ ℂ) := by
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hsint.isAlgebraic]
    apply Algebra.adjoin_le
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hσs
  have hζE : ζ ∉ (ℚ⟮s⟯ : IntermediateField ℚ ℂ) := by
    intro h
    have h1 : σ ζ = ζ := hEfix h
    rw [hσζ] at h1
    have h2 : ζ ^ 2 = 1 := by
      have : ζ * ζ = 1 := by
        calc ζ * ζ = ζ * ζ⁻¹ := by rw [h1]
          _ = 1 := mul_inv_cancel₀ (hprim.ne_zero (by omega))
      simpa [sq] using this
    have := hprim.dvd_of_pow_eq_one 2 h2
    have := Nat.le_of_dvd (by norm_num) this
    omega
  set E : IntermediateField ℚ ℂ := ℚ⟮s⟯ with hE
  have hEfin : Module.finrank ℚ E = (minpoly ℚ s).natDegree :=
    IntermediateField.adjoin.finrank hsint
  have hζintE : IsIntegral E ζ := hζint.tower_top
  have hsE : s ∈ E := IntermediateField.mem_adjoin_simple_self ℚ s
  have hdeg2 : Module.finrank E (E⟮ζ⟯) = 2 := by
    rw [IntermediateField.adjoin.finrank hζintE]
    apply le_antisymm
    · let sE : E := ⟨s, hsE⟩
      have hroot : Polynomial.aeval ζ (Polynomial.X ^ 2 - Polynomial.C sE * Polynomial.X + 1 : Polynomial E) = 0 := by
        simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one]
        show ζ ^ 2 - s * ζ + 1 = 0
        rw [hs]
        have hz : ζ ≠ 0 := hprim.ne_zero (by omega)
        field_simp
        ring
      have hne : (Polynomial.X ^ 2 - Polynomial.C sE * Polynomial.X + 1 : Polynomial E) ≠ 0 := by
        intro h0
        have := congrArg (fun p => p.coeff 2) h0
        simp [Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_C_mul] at this
      have hd := minpoly.degree_le_of_ne_zero E ζ hne hroot
      have hdeg : (Polynomial.X ^ 2 - Polynomial.C sE * Polynomial.X + 1 : Polynomial E).natDegree = 2 := by
        compute_degree!
      have := Polynomial.natDegree_le_natDegree hd
      omega
    · by_contra hlt
      have hpos : 0 < (minpoly E ζ).natDegree := minpoly.natDegree_pos hζintE
      have h1 : (minpoly E ζ).natDegree = 1 := by omega
      rw [minpoly.natDegree_eq_one_iff] at h1
      obtain ⟨y, hy⟩ := h1
      exact hζE (by rw [← hy]; exact y.2)
  have htower := Module.finrank_mul_finrank ℚ E (E⟮ζ⟯)
  have hrs : ((E⟮ζ⟯).restrictScalars ℚ) = (ℚ⟮ζ⟯ : IntermediateField ℚ ℂ) := by
    have hh : ((E⟮ζ⟯).restrictScalars ℚ) = (ℚ⟮s, ζ⟯ : IntermediateField ℚ ℂ) :=
      IntermediateField.adjoin_simple_adjoin_simple ℚ s ζ
    rw [hh]
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rcases hx with rfl | hx
      · exact hsF
      · rw [Set.mem_singleton_iff] at hx; subst hx; exact IntermediateField.mem_adjoin_simple_self ℚ ζ
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff] at hx; subst hx
      exact IntermediateField.subset_adjoin ℚ _ (by simp)
  have hfr : Module.finrank ℚ (E⟮ζ⟯) = Module.finrank ℚ ((E⟮ζ⟯).restrictScalars ℚ) := rfl
  rw [hdeg2, hEfin, hfr, hrs, hFfin] at htower
  exact htower

#print axioms natDegree_minpoly_cos

theorem totient_six {n : ℕ} (h : n.totient = 6) : n = 7 ∨ n = 9 ∨ n = 14 ∨ n = 18 := by
  have hn : n ≠ 0 := by rintro rfl; simp at h
  have hdvd : n ∣ 252 := by
    rw [← Nat.factorization_le_iff_dvd hn (by norm_num)]
    intro p
    by_cases hp : p.Prime
    · rcases Nat.eq_zero_or_pos (n.factorization p) with h0 | hpos
      · rw [h0]; exact Nat.zero_le _
      · set v := n.factorization p with hv
        have hd : p ^ v ∣ n := Nat.ordProj_dvd n p
        have h1 := Nat.totient_dvd_of_dvd hd
        rw [h, Nat.totient_prime_pow hp hpos] at h1
        have hle : p ^ (v - 1) * (p - 1) ≤ 6 := Nat.le_of_dvd (by norm_num) h1
        have hp2 := hp.two_le
        have hv3 : v ≤ 3 := by
          by_contra hc
          have h8 : 2 ^ 3 ≤ p ^ (v - 1) :=
            le_trans (Nat.pow_le_pow_left hp2 3) (Nat.pow_le_pow_right (by omega) (by omega))
          have : 1 ≤ p - 1 := by omega
          nlinarith
        have hp7 : p ≤ 7 := by
          by_contra hc
          have h1' : 1 ≤ p ^ (v - 1) := Nat.one_le_pow _ _ (by omega)
          have h7 : 7 ≤ p - 1 := by omega
          nlinarith
        have key : p ^ v ∣ 252 := by
          interval_cases p <;> interval_cases v <;>
            first | (norm_num; done) | (exfalso; norm_num at h1; done) | (exfalso; norm_num at hp; done)
        exact (hp.pow_dvd_iff_le_factorization (by norm_num)).mp key
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hle : n ≤ 252 := Nat.le_of_dvd (by norm_num) hdvd
  have key : ∀ m < 253, m.totient = 6 → m = 7 ∨ m = 9 ∨ m = 14 ∨ m = 18 := by decide +kernel
  exact key n (by omega) h

#print axioms totient_six

theorem den_ge_three (q : ℚ) (hq1 : (1 : ℚ) / 6 < q) (hq2 : q < 1 / 4) : 3 ≤ q.den := by
  by_contra hc
  have hd : q.den = 1 ∨ q.den = 2 := by have := q.den_pos; omega
  have hnum : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
  rcases hd with hd | hd <;> rw [hd] at hnum <;> push_cast at hnum
  · have h1 : (0 : ℚ) < q.num := by rw [hnum]; linarith
    have h2 : (q.num : ℚ) < 1 := by rw [hnum]; linarith
    have h1' : 0 < q.num := by exact_mod_cast h1
    have h2' : q.num < 1 := by exact_mod_cast h2
    omega
  · have h1 : (0 : ℚ) < q.num := by rw [hnum]; linarith
    have h2 : (q.num : ℚ) < 1 := by rw [hnum]; linarith
    have h1' : 0 < q.num := by exact_mod_cast h1
    have h2' : q.num < 1 := by exact_mod_cast h2
    omega

theorem deg_two_sin_half (r : ℚ) (hr0 : 0 < r) (hr1 : r < 1 / 3) :
    (minpoly ℚ (2 * Real.sin (r * Real.pi / 2))).natDegree * 2 = ((((1 - r) / 4 : ℚ)).den).totient := by
  set q : ℚ := (1 - r) / 4 with hq
  have hq1 : (1 : ℚ) / 6 < q := by rw [hq]; linarith
  have hq2 : q < 1 / 4 := by rw [hq]; linarith
  have h3 : 3 ≤ q.den := den_ge_three q hq1 hq2
  have key := natDegree_minpoly_cos q h3
  have hqR : ((q : ℚ) : ℝ) = (1 - (r : ℝ)) / 4 := by rw [hq]; push_cast; ring
  have hθ : (2 * Real.pi * (q : ℝ)) = Real.pi / 2 - (r : ℝ) * Real.pi / 2 := by rw [hqR]; ring
  have hcast : (Complex.exp (2 * Real.pi * Complex.I * q) + (Complex.exp (2 * Real.pi * Complex.I * q))⁻¹)
      = ((2 * Real.sin (r * Real.pi / 2) : ℝ) : ℂ) := by
    have e1 : (2 * Real.pi * Complex.I * (q : ℂ)) = ((2 * Real.pi * q : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e1, ← Complex.exp_neg]
    have h2 := Complex.two_cos ((2 * Real.pi * q : ℝ) : ℂ)
    rw [neg_mul] at h2
    have hc : Real.cos (2 * Real.pi * q) = Real.sin (r * Real.pi / 2) := by
      rw [hθ, Real.cos_pi_div_two_sub]
    rw [← h2, ← Complex.ofReal_cos, hc]
    push_cast; ring
  rw [hcast] at key
  rw [show (((2 * Real.sin (r * Real.pi / 2) : ℝ)) : ℂ) = algebraMap ℝ ℂ (2 * Real.sin (r * Real.pi / 2)) from rfl] at key
  rw [minpoly.algebraMap_eq (A := ℚ) (B := ℝ) (B' := ℂ) Complex.ofReal_injective] at key
  exact key

#print axioms deg_two_sin_half

/-- CORRECTED Beeson TT-II Lemma 20.  `alpha = r * pi`, `r` rational, `0 < r < 1/3` (so `beta = (pi - 3 alpha)/2 > 0` and `alpha < pi/3`),
`s = 2 sin(alpha/2)`.  Then `s` has degree exactly `3` over `Q` iff `alpha = pi/7` (`beta = 2 pi/7`) or `alpha = pi/9` (`beta = pi/3`).
The printed list (`alpha = 2 pi/7`, `2 pi/9`) is wrong: there `s` has degree 6 (`l20_printed_pi7_deg6`, `l20_printed_pi9_deg6`). -/
theorem l20_corrected (r : ℚ) (hr0 : 0 < r) (hr1 : r < 1 / 3) :
    (minpoly ℚ (2 * Real.sin (r * Real.pi / 2))).natDegree = 3 ↔ r = 1 / 7 ∨ r = 1 / 9 := by
  have hdeg := deg_two_sin_half r hr0 hr1
  set q : ℚ := (1 - r) / 4 with hq
  have hq1 : (1 : ℚ) / 6 < q := by rw [hq]; linarith
  have hq2 : q < 1 / 4 := by rw [hq]; linarith
  have hr : r = 1 - 4 * q := by rw [hq]; ring
  constructor
  · intro h3
    have hφ : q.den.totient = 6 := by rw [← hdeg, h3]
    have hcop := q.reduced
    have hnum : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
    have hdpos : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
    have i1 : (q.den : ℚ) < 6 * q.num := by rw [hnum]; nlinarith
    have i2 : (4 : ℚ) * q.num < q.den := by rw [hnum]; nlinarith
    have i1' : (q.den : ℤ) < 6 * q.num := by exact_mod_cast i1
    have i2' : 4 * q.num < (q.den : ℤ) := by exact_mod_cast i2
    rcases totient_six hφ with h | h | h | h
    · rw [h] at i1' i2'; omega
    · rw [h] at i1' i2'
      have hn : q.num = 2 := by push_cast at i1' i2'; omega
      right
      rw [hn, h] at hnum
      rw [hr]; push_cast at hnum; linarith
    · rw [h] at i1' i2'
      have hn : q.num = 3 := by push_cast at i1' i2'; omega
      left
      rw [hn, h] at hnum
      rw [hr]; push_cast at hnum; linarith
    · rw [h] at i1' i2'
      have hn : q.num = 4 := by push_cast at i1' i2'; omega
      rw [hn, h] at hcop
      exact absurd hcop (by decide)
  · rintro (rfl | rfl)
    · have hd : (((1 - (1 / 7 : ℚ)) / 4 : ℚ)).den = 14 := by
        rw [show ((1 - (1 / 7 : ℚ)) / 4 : ℚ) = 3 / 14 by norm_num]; decide +kernel
      rw [hd] at hdeg
      have : Nat.totient 14 = 6 := by decide +kernel
      omega
    · have hd : (((1 - (1 / 9 : ℚ)) / 4 : ℚ)).den = 9 := by
        rw [show ((1 - (1 / 9 : ℚ)) / 4 : ℚ) = 2 / 9 by norm_num]; decide +kernel
      rw [hd] at hdeg
      have : Nat.totient 9 = 6 := by decide +kernel
      omega

#print axioms l20_corrected

/-- Printed candidate `alpha = 2 pi/7`: `s = 2 sin(pi/7)` has degree 6, not 3. -/
theorem l20_printed_pi7_deg6 :
    (minpoly ℚ (2 * Real.sin (((2 / 7 : ℚ) : ℝ) * Real.pi / 2))).natDegree = 6 := by
  have hdeg := deg_two_sin_half (2 / 7) (by norm_num) (by norm_num)
  have hd : (((1 - (2 / 7 : ℚ)) / 4 : ℚ)).den = 28 := by
    rw [show ((1 - (2 / 7 : ℚ)) / 4 : ℚ) = 5 / 28 by norm_num]; decide +kernel
  rw [hd] at hdeg
  have : Nat.totient 28 = 12 := by decide +kernel
  omega

/-- Printed candidate `alpha = 2 pi/9`: `s = 2 sin(pi/9)` has degree 6, not 3. -/
theorem l20_printed_pi9_deg6 :
    (minpoly ℚ (2 * Real.sin (((2 / 9 : ℚ) : ℝ) * Real.pi / 2))).natDegree = 6 := by
  have hdeg := deg_two_sin_half (2 / 9) (by norm_num) (by norm_num)
  have hd : (((1 - (2 / 9 : ℚ)) / 4 : ℚ)).den = 36 := by
    rw [show ((1 - (2 / 9 : ℚ)) / 4 : ℚ) = 7 / 36 by norm_num]; decide +kernel
  rw [hd] at hdeg
  have : Nat.totient 36 = 12 := by decide +kernel
  omega

#print axioms l20_printed_pi7_deg6
#print axioms l20_printed_pi9_deg6

end Erdos634.Draft.BeesonOther1206L20Corr
