import Mathlib
import Erdos634.Draft.LaczFormal23B

/-!
# Wk37L8: Laczkovich, Combinatorica 10 (1990), Lemma 8, as printed (2026-11-25)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), p. 288, Lemma 8 and its proof), Beeson-Zhang; the project's `KConj` (Galois embedding
`zeta -> zeta^m`) and `L23B` (the `m = 1 (mod 4)` real form).

Printed Lemma 8.  "Let `n` be a non-zero integer and put `zeta = e^{(pi/2n) i}`.  Then `cot (a/n) pi in Q(zeta)` for every integer `a` not
divisible by `n`.  In addition, if `k` is prime to `2n` then there is an automorphism `phi` of `Q(zeta)` such that
`phi(cot (a/n) pi) = (-1)^((k-1)/2) cot (ak/n) pi` for every `a` not divisible by `n`."

* `lemma8_mem`: first half (the existing `L23B.cot_mem_Kf`, re-exported).
* `lemma8_print`: second half for a natural `k` with `Nat.Coprime k (2n)`; `Kf n = Q(zeta)` as the intermediate field `Q<zeta> <= C`,
  `phi : Kf n ≃ₐ[ℚ] Kf n` (a field automorphism of `Q(zeta)`), `phi (zeta) = zeta^k` (the automorphism of the print's proof), and the
  displayed identity for every `a` with `¬ n ∣ a`, in `C` (the cotangent as a real number cast to `C`).
* `lemma8_print_int`: the same for an INTEGER `k` (possibly negative), `Int.gcd k (2n) = 1`, exponent `(k-1)/2` in `ℤ` (zpow in `C`).
  Both readings of "integer `k`" are given; the print does not say whether `k > 0`.
* Witnesses: `lemma8_witness_n8_k3` (n = 8, k = 3: the sign is `-1`, `phi(cot(pi/8)) = - cot(3 pi/8)`, with the numerically checked sign
  instantiated by the theorem itself), `lemma8_witness_n8_kneg` (k = -1).
Statement choice (flagged for the author, not decided): the print says "automorphism of `Q(zeta)`" and the values `cot` are real while `Q(zeta)`
is not real; we formalize exactly that (the automorphism is of the complex field, the identity is in `C`).  The real-valued restriction
is `L23B.exists_cot_hom` (`m = 1 mod 4` only).
-/

open Complex

namespace Erdos634.Draft.Wk37L8

open Erdos634.Laczkovich.L1990A (lcot)
open Erdos634.Laczkovich.L23B
open Erdos634.Geometry.CaseA.LemmaV (zeta Kf zeta_prim zeta_pow_n)

/-- First half of Lemma 8. -/
theorem lemma8_mem {n : ℕ} (hn : 0 < n) {a : ℤ} (ha : ¬ (n : ℤ) ∣ a) :
    ((lcot ((a : ℝ) * Real.pi / n) : ℝ) : ℂ) ∈ Kf n := cot_mem_Kf hn ha

theorem zeta_gen_mem (n : ℕ) : zeta n ∈ Kf n := IntermediateField.mem_adjoin_simple_self ℚ (zeta n)

set_option synthInstance.maxHeartbeats 400000 in
/-- The automorphism `zeta -> zeta^k` of `K = Q(zeta)`, `k` prime to `4n`. -/
theorem exists_aut {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k.Coprime (4 * n)) :
    ∃ φ : Kf n ≃ₐ[ℚ] Kf n,
      φ (IntermediateField.AdjoinSimple.gen ℚ (zeta n)) = (IntermediateField.AdjoinSimple.gen ℚ (zeta n)) ^ k := by
  have hζ := zeta_prim hn
  have hint : IsIntegral ℚ (zeta n) := (hζ.isIntegral (by omega)).tower_top
  set g : Kf n := IntermediateField.AdjoinSimple.gen ℚ (zeta n) with hg
  have hroot : g ^ k ∈ (minpoly ℚ (zeta n)).aroots (Kf n) := by
    rw [Polynomial.mem_aroots]
    refine ⟨minpoly.ne_zero hint, ?_⟩
    have h1 := Polynomial.aeval_algHom_apply (Kf n).val (g ^ k) (minpoly ℚ (zeta n))
    have h2 : (Kf n).val (Polynomial.aeval (g ^ k) (minpoly ℚ (zeta n))) = 0 := by
      rw [← h1, map_pow]
      have hgv : (Kf n).val g = zeta n := rfl
      rw [hgv, ← Polynomial.cyclotomic_eq_minpoly_rat hζ (by omega)]
      have h := (Polynomial.isRoot_cyclotomic_iff_charZero (R := ℂ) (by omega : 0 < 4 * n)).mpr
        (hζ.pow_of_coprime k hk)
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
      exact h
    exact (map_eq_zero_iff _ (Kf n).val.injective).mp h2
  let τ : Kf n →ₐ[ℚ] Kf n := (IntermediateField.algHomAdjoinIntegralEquiv ℚ hint).symm ⟨g ^ k, hroot⟩
  have hτ : τ g = g ^ k := IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint _
  haveI : FiniteDimensional ℚ (Kf n) := IntermediateField.adjoin.finiteDimensional hint
  exact ⟨AlgEquiv.ofBijective τ (AlgHom.bijective τ), hτ⟩

theorem coprime4 {n k : ℕ} (hk : k.Coprime (2 * n)) : k.Coprime (4 * n) := by
  have h2 : k.Coprime 2 := Nat.Coprime.coprime_mul_right_right hk
  have h4 : k.Coprime 4 := by simpa using Nat.Coprime.pow_right 2 h2
  have hn : k.Coprime n := Nat.Coprime.coprime_mul_left_right hk
  exact Nat.Coprime.mul_right h4 hn

theorem odd_of_coprime {n k : ℕ} (hk : k.Coprime (2 * n)) : k % 2 = 1 := by
  have h2 : k.Coprime 2 := Nat.Coprime.coprime_mul_right_right hk
  by_contra h
  have : 2 ∣ Nat.gcd k 2 := Nat.dvd_gcd (by omega) (dvd_refl 2)
  rw [h2] at this; norm_num at this

/-- **Lemma 8 (second half) as printed, natural `k`.** -/
theorem lemma8_print {n k : ℕ} (hn : 0 < n) (hk : k.Coprime (2 * n)) :
    ∃ φ : Kf n ≃ₐ[ℚ] Kf n,
      φ (IntermediateField.AdjoinSimple.gen ℚ (zeta n)) = (IntermediateField.AdjoinSimple.gen ℚ (zeta n)) ^ k ∧
      ∀ (a : ℤ) (ha : ¬ (n : ℤ) ∣ a),
        ((φ ⟨((lcot ((a : ℝ) * Real.pi / n) : ℝ) : ℂ), cot_mem_Kf hn ha⟩ : Kf n) : ℂ)
          = (-1 : ℂ) ^ ((k - 1) / 2) * ((lcot (((a * k : ℤ) : ℝ) * Real.pi / n) : ℝ) : ℂ) := by
  have hk4 := coprime4 hk
  obtain ⟨φ, hφ⟩ := exists_aut hn hk4
  refine ⟨φ, hφ, fun a ha => ?_⟩
  set σ : Kf n →ₐ[ℚ] ℂ := (Kf n).val.comp φ.toAlgHom with hσdef
  have hσ : σ (IntermediateField.AdjoinSimple.gen ℚ (zeta n)) = zeta n ^ k := by
    show (Kf n).val (φ (IntermediateField.AdjoinSimple.gen ℚ (zeta n))) = _
    rw [hφ, map_pow]; rfl
  have hodd := odd_of_coprime hk
  have hkn : k.Coprime n := Nat.Coprime.coprime_mul_left_right hk
  have hs := sin_ne_zero_of_not_dvd hn ha
  have hs' := sin_ne_zero_of_not_dvd hn (not_dvd_mul (m := k) ha hkn)
  have hE := Erdos634.Geometry.A1Field.exp_int_mem hn a
  have hk' : (⟨((lcot ((a : ℝ) * Real.pi / n) : ℝ) : ℂ), cot_mem_Kf hn ha⟩ : Kf n) =
      ⟨I, Erdos634.KConj.I_mem hn⟩ *
        (⟨Complex.exp (((a : ℝ) * Real.pi / n : ℝ) * I), hE⟩ +
          ⟨Complex.exp (((a : ℝ) * Real.pi / n : ℝ) * I), hE⟩⁻¹) *
        (⟨Complex.exp (((a : ℝ) * Real.pi / n : ℝ) * I), hE⟩ -
          ⟨Complex.exp (((a : ℝ) * Real.pi / n : ℝ) * I), hE⟩⁻¹)⁻¹ := by
    apply Subtype.ext
    show (((lcot ((a : ℝ) * Real.pi / n)) : ℝ) : ℂ) = _
    rw [cot_complex _ hs]
    simp [div_eq_mul_inv]
  have hσc : ∀ x : Kf n, σ x = ((φ x : Kf n) : ℂ) := fun x => rfl
  rw [← hσc, hk']
  have hI : σ ⟨I, Erdos634.KConj.I_mem hn⟩ = I ^ k := by
    have e : (⟨I, Erdos634.KConj.I_mem hn⟩ : Kf n) = (IntermediateField.AdjoinSimple.gen ℚ (zeta n)) ^ n := by
      ext; simp [zeta_pow_n hn]
    rw [e, map_pow, hσ, ← pow_mul, mul_comm, pow_mul, zeta_pow_n hn]
  have hX := Erdos634.KConj.sigma_exp σ hσ hn a
  simp only [map_mul, map_add, map_inv₀, map_sub, hI, hX]
  have e := cot_complex (((a * k : ℤ) : ℝ) * Real.pi / n) hs'
  have hcast : (((a * k : ℤ) : ℝ) * Real.pi / n : ℝ) = (((a : ℤ) * (k : ℤ) : ℤ) : ℝ) * Real.pi / n := rfl
  rw [e]
  have hIk : I ^ k = (-1 : ℂ) ^ ((k - 1) / 2) * I := by
    obtain ⟨q, hq⟩ : ∃ q, k = 2 * q + 1 := ⟨k / 2, by omega⟩
    rw [hq, pow_succ, pow_mul, Complex.I_sq]
    have : (2 * q + 1 - 1) / 2 = q := by omega
    rw [this]
  rw [hIk]
  simp only [Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  ring

/-- Natural `k`, the sign written as `(-1)^((k-1)/2)`; witness `n = 8`, `k = 3`: the statement is not vacuous and the sign is `-1`. -/
theorem lemma8_witness_n8_k3 :
    ∃ φ : Kf 8 ≃ₐ[ℚ] Kf 8,
      ((φ ⟨((lcot (((1 : ℤ) : ℝ) * Real.pi / (8 : ℕ)) : ℝ) : ℂ), cot_mem_Kf (by norm_num) (by norm_num)⟩ : Kf 8) : ℂ)
        = - ((lcot (((1 * 3 : ℤ) : ℝ) * Real.pi / (8 : ℕ)) : ℝ) : ℂ) := by
  obtain ⟨φ, -, h⟩ := lemma8_print (n := 8) (k := 3) (by norm_num) (by norm_num)
  refine ⟨φ, ?_⟩
  rw [h 1 (by norm_num)]
  norm_num

theorem lcot_neg (x : ℝ) : lcot (-x) = - lcot x := by
  unfold lcot; rw [Real.cos_neg, Real.sin_neg, div_neg]

/-- **Lemma 8 (second half) as printed, integer `k`** (negative allowed): `Int.gcd k (2n) = 1`, exponent `(k-1)/2 ∈ ℤ`. -/
theorem lemma8_print_int {n : ℕ} (hn : 0 < n) {k : ℤ} (hk : Int.gcd k (2 * n) = 1) :
    ∃ φ : Kf n ≃ₐ[ℚ] Kf n,
      ∀ (a : ℤ) (ha : ¬ (n : ℤ) ∣ a),
        ((φ ⟨((lcot ((a : ℝ) * Real.pi / n) : ℝ) : ℂ), cot_mem_Kf hn ha⟩ : Kf n) : ℂ)
          = (-1 : ℂ) ^ ((k - 1) / 2) * ((lcot (((a * k : ℤ) : ℝ) * Real.pi / n) : ℝ) : ℂ) := by
  have hcop : k.natAbs.Coprime (2 * n) := by
    have : Int.gcd k ((2 * n : ℕ) : ℤ) = 1 := by simpa using hk
    simpa [Int.gcd, Nat.Coprime] using this
  have hodd := odd_of_coprime hcop
  obtain ⟨φ, -, h⟩ := lemma8_print hn hcop
  refine ⟨φ, fun a ha => ?_⟩
  rw [h a ha]
  rcases Int.natAbs_eq k with hkk | hkk
  · -- k = natAbs k
    have e1 : ((k - 1) / 2 : ℤ) = (((k.natAbs - 1) / 2 : ℕ) : ℤ) := by omega
    have e2 : ((a * (k.natAbs : ℕ) : ℤ)) = a * k := by rw [← hkk]
    rw [e1, zpow_natCast, e2]
  · -- k = - natAbs k
    have e1 : ((k - 1) / 2 : ℤ) = -(((k.natAbs - 1) / 2 : ℕ) : ℤ) - 1 := by omega
    have e2 : ((a * (k.natAbs : ℕ) : ℤ)) = -(a * k) := by linear_combination a * hkk
    have e3 : (((-(a * k) : ℤ) : ℝ) * Real.pi / n) = -(((a * k : ℤ) : ℝ) * Real.pi / n) := by
      push_cast; ring
    rw [e1, e2, e3, lcot_neg]
    have hneg : ((-1 : ℂ) ^ (-(((k.natAbs - 1) / 2 : ℕ) : ℤ) - 1))
        = - (-1 : ℂ) ^ (((k.natAbs - 1) / 2 : ℕ)) := by
      rw [zpow_sub₀ (by norm_num), zpow_neg, zpow_natCast, zpow_one]
      rcases Nat.even_or_odd ((k.natAbs - 1) / 2) with he | ho
      · rw [he.neg_one_pow]; norm_num
      · rw [ho.neg_one_pow]; norm_num
    rw [hneg]
    push_cast
    ring

/-- Witness (negative `k`): `n = 8`, `k = -1`, i.e. `phi = complex conjugation on the cyclotomic field`-type automorphism with the
sign `(-1)^(-1) = -1`: `phi (cot (pi/8)) = - cot(-pi/8) = cot (pi/8)`. -/
theorem lemma8_witness_n8_kneg :
    ∃ φ : Kf 8 ≃ₐ[ℚ] Kf 8,
      ((φ ⟨((lcot (((1 : ℤ) : ℝ) * Real.pi / (8 : ℕ)) : ℝ) : ℂ), cot_mem_Kf (by norm_num) (by norm_num)⟩ : Kf 8) : ℂ)
        = (-1 : ℂ) ^ (((-1 : ℤ) - 1) / 2) * ((lcot (((1 * (-1) : ℤ) : ℝ) * Real.pi / (8 : ℕ)) : ℝ) : ℂ) := by
  obtain ⟨φ, h⟩ := lemma8_print_int (n := 8) (k := -1) (by norm_num) (by decide)
  exact ⟨φ, h 1 (by norm_num)⟩

end Erdos634.Draft.Wk37L8

#print axioms Erdos634.Draft.Wk37L8.lemma8_mem
#print axioms Erdos634.Draft.Wk37L8.lemma8_print
#print axioms Erdos634.Draft.Wk37L8.lemma8_print_int
#print axioms Erdos634.Draft.Wk37L8.lemma8_witness_n8_k3
#print axioms Erdos634.Draft.Wk37L8.lemma8_witness_n8_kneg
