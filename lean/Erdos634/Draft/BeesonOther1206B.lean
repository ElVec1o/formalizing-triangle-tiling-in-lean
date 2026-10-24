-- Draft/BeesonOther1206B.lean -- Beeson, "Triangle tiling I: the tile is similar to ABC or has a
-- right angle" (arXiv 1206.2231), Lemma 4, 5, 6 and the exclusivity clause of Theorem 2.
-- Credit: Beeson (statements, printed proofs; Lemma 4's proof is attributed there to Will Sawin);
-- Laczkovich, Zhang, Herdt, Rosu, Paliy for the surrounding project.  NOTE / UNAUDITED.  2026-10-24.
-- RESULT ON LEMMA 6: the printed statement is FALSE as written.  N = 5: N/2 = (3/2)^2 + (1/2)^2 is a
-- sum of two rational squares but N is odd.  The printed proof errs at "p^2 and q^2 are divisible by 4,
-- so p^2+q^2 is divisible by 8" (4 + 4 = 8 needs more; e.g. 16 + 4 = 20 = 4*5).  Formalized below as
-- `lemma6_false`; a corrected statement (N/2 in S iff N in S) is `lemma6_corrected`.
-- Lemma 4 is `Nat.eq_sq_add_sq_iff` (Mathlib) plus clearing denominators, as in Sawin's argument.
-- Theorem 2 exclusivity (x^2+y^2 = 3z^2 only trivially) is proved by the 3-adic valuation (not the
-- printed mod-4 descent).
import Mathlib

namespace Erdos634.Draft.BeesonOther1206B

/-! ### Lemma 4 -/

theorem lemma4 (N : ℕ) (h : ∃ p q : ℚ, (N : ℚ) = p ^ 2 + q ^ 2) :
    ∃ x y : ℕ, N = x ^ 2 + y ^ 2 := by
  obtain ⟨p, q, hpq⟩ := h
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨0, 0, by simp⟩
  have hw0 : p.den * q.den ≠ 0 := Nat.mul_ne_zero p.den_nz q.den_nz
  have key : (N : ℤ) * ((p.den * q.den : ℕ) : ℤ) ^ 2 = (p.num * q.den) ^ 2 + (q.num * p.den) ^ 2 := by
    have : (((N : ℤ) * ((p.den * q.den : ℕ) : ℤ) ^ 2 : ℤ) : ℚ)
        = (((p.num * q.den) ^ 2 + (q.num * p.den) ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [← Rat.mul_den_eq_num p, ← Rat.mul_den_eq_num q, hpq]
      ring
    exact_mod_cast this
  have key' : N * (p.den * q.den) ^ 2
      = (p.num * q.den).natAbs ^ 2 + (q.num * p.den).natAbs ^ 2 := by
    have h1 := Int.natAbs_sq (p.num * q.den)
    have h2 := Int.natAbs_sq (q.num * p.den)
    zify
    push_cast at key ⊢
    rw [sq_abs, sq_abs]
    exact key
  have hF := Nat.eq_sq_add_sq_iff.mp ⟨_, _, key'⟩
  apply Nat.eq_sq_add_sq_iff.mpr
  intro r hr h3
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
  haveI := Fact.mk hrp
  have hN0 : N ≠ 0 := hN.ne'
  have hmem : r ∈ (N * (p.den * q.den) ^ 2).primeFactors :=
    Nat.mem_primeFactors.2 ⟨hrp, Dvd.dvd.mul_right (Nat.dvd_of_mem_primeFactors hr) _,
      mul_ne_zero hN0 (pow_ne_zero 2 hw0)⟩
  have h4 := hF r hmem h3
  rw [padicValNat.mul hN0 (pow_ne_zero 2 hw0), padicValNat.pow 2 hw0] at h4
  exact (Nat.even_add.1 h4).2 (even_two_mul _)

/-! ### Lemma 5 -/

def SumTwoRatSq (x : ℚ) : Prop := ∃ u v : ℚ, x = u ^ 2 + v ^ 2

theorem lemma5_mul {x y : ℚ} (hx : SumTwoRatSq x) (hy : SumTwoRatSq y) : SumTwoRatSq (x * y) := by
  obtain ⟨u, v, rfl⟩ := hx
  obtain ⟨p, q, rfl⟩ := hy
  exact ⟨u * p - v * q, v * p + u * q, by ring⟩

theorem lemma5_div {x y : ℚ} (hx : SumTwoRatSq x) (hy : SumTwoRatSq y) (hy0 : y ≠ 0) :
    SumTwoRatSq (x / y) := by
  obtain ⟨u, v, rfl⟩ := hx
  obtain ⟨p, q, rfl⟩ := hy
  refine ⟨(u * p + v * q) / (p ^ 2 + q ^ 2), (v * p - u * q) / (p ^ 2 + q ^ 2), ?_⟩
  field_simp
  ring

/-! ### Lemma 6: false as printed; corrected form -/

theorem lemma6_false :
    ∃ N : ℕ, SumTwoRatSq ((N : ℚ) / 2) ∧ ¬ Even N :=
  ⟨5, ⟨3 / 2, 1 / 2, by norm_num⟩, by decide⟩

theorem lemma6_corrected (N : ℚ) : SumTwoRatSq (N / 2) ↔ SumTwoRatSq N := by
  have h2 : SumTwoRatSq 2 := ⟨1, 1, by norm_num⟩
  have h12 : SumTwoRatSq (1 / 2) := ⟨1 / 2, 1 / 2, by norm_num⟩
  constructor
  · intro h
    have := lemma5_mul h h2
    rwa [div_mul_cancel₀ _ (two_ne_zero)] at this
  · intro h
    simpa [div_eq_mul_inv, one_div] using lemma5_mul h h12

/-! ### Theorem 2: exclusivity -/

theorem exclusive (N : ℕ) (hN : 0 < N) :
    ¬ ((∃ e f : ℕ, N = e ^ 2 + f ^ 2) ∧ ∃ m : ℕ, N = 3 * m ^ 2) := by
  rintro ⟨hs, m, rfl⟩
  have hm : m ≠ 0 := by rintro rfl; simp at hN
  haveI := Fact.mk Nat.prime_three
  have h := Nat.eq_sq_add_sq_iff.mp hs 3
    (Nat.mem_primeFactors.2 ⟨Nat.prime_three, dvd_mul_right 3 _, by positivity⟩) (by norm_num)
  rw [padicValNat.mul (by norm_num) (pow_ne_zero 2 hm), padicValNat.pow 2 hm,
    padicValNat_self] at h
  exact absurd ((Nat.even_add.1 h).2 (even_two_mul _)) (by decide)

theorem no_sol_3sq (x y z : ℤ) (h : x ^ 2 + y ^ 2 = 3 * z ^ 2) : x = 0 ∧ y = 0 ∧ z = 0 := by
  by_cases hz : z = 0
  · subst hz
    refine ⟨by nlinarith [sq_nonneg x, sq_nonneg y], by nlinarith [sq_nonneg x, sq_nonneg y], rfl⟩
  · exfalso
    apply exclusive (3 * z.natAbs ^ 2) (by positivity)
    refine ⟨⟨x.natAbs, y.natAbs, ?_⟩, z.natAbs, rfl⟩
    zify
    rw [sq_abs, sq_abs, sq_abs]
    exact h.symm

/-! ### Witnesses -/

example : ∃ x y : ℕ, 5 = x ^ 2 + y ^ 2 := lemma4 5 ⟨11 / 5, 2 / 5, by norm_num⟩
-- the tile count 143 = 11 * 13 is not a sum of two squares, consistent with `exclusive`/`lemma4`:
example : ¬ ∃ x y : ℕ, 143 = x ^ 2 + y ^ 2 := by
  rintro ⟨x, y, h⟩
  have hx : x ≤ 12 := by nlinarith
  have hy : y ≤ 12 := by nlinarith
  interval_cases x <;> interval_cases y <;> omega

end Erdos634.Draft.BeesonOther1206B

#print axioms Erdos634.Draft.BeesonOther1206B.lemma4
#print axioms Erdos634.Draft.BeesonOther1206B.lemma5_mul
#print axioms Erdos634.Draft.BeesonOther1206B.lemma5_div
#print axioms Erdos634.Draft.BeesonOther1206B.lemma6_false
#print axioms Erdos634.Draft.BeesonOther1206B.lemma6_corrected
#print axioms Erdos634.Draft.BeesonOther1206B.exclusive
#print axioms Erdos634.Draft.BeesonOther1206B.no_sol_3sq
