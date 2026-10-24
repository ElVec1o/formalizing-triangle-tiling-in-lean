import Mathlib
import Erdos634.Draft.BeesonOther1206A
import Erdos634.Draft.BeesonOtherRefute11

/-!
# Beeson, Triangle tiling V (arXiv 1206.2228v2), Theorem 6 (angles alpha, 2 alpha), 120-degree tile

NOTE / UNAUDITED.  2026-10-24.  Credit: Beeson (statement, printed proof); Laczkovich, Zhang, Herdt, Rosu, Paliy
for the surrounding project.  Formalization debt, not progress on the /goal outcomes.

Printed proof uses ONLY: the three area equations (15)-(17), Lemma 18 (trig, used to obtain them), Lemma 21/22
(coprimality of `a+b`, `a+2b` with `c`).  It does NOT use TT-V Theorem 1 or Lemma 7 (refuted by N = 99, 126, 240, 264),
so the statement is not void.  Scope, stated exactly: the algebraic core.  Hypotheses: the area equations (15),(16),(17) for
positive integers (N, X, Y, Z), a 120-degree integer tile `c^2 = a^2+ab+b^2` with no common prime of a, b, c.  The
trigonometric derivation of (15)-(17) from the angles is NOT redone here (Beeson's printed step, via lemma18).
Conclusion: his formulas for N, X, Y, Z, and the printed bound `N >= 264`.
Non-vacuity: the real 264-tiling (`R264Tiling`, target sides 98*(49,77,72)), k = 1, tile (a,b,c) = (5,3,7).
-/

namespace Erdos634.Draft.BeesonOther1206Thm6

/-- Lemma 22 (Beeson TT-V): `a + 2b` is coprime to `c`. -/
theorem lemma22 (a b c : ℤ) (h : c ^ 2 = a ^ 2 + a * b + b ^ 2)
    (hcop : ∀ p : ℤ, Prime p → p ∣ a → p ∣ b → p ∣ c → False) : IsCoprime (a + 2 * b) c := by
  apply isCoprime_of_prime_dvd
  · rintro ⟨h1, h2⟩
    subst h2
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a + 2 * b)]
    subst ha
    have hb : b = 0 := by omega
    subst hb
    exact hcop 2 Int.prime_two (by simp) (by simp) (by simp)
  · intro p hp hP hC
    have h3a : p ∣ 3 * a ^ 2 := by
      have e : 3 * a ^ 2 = 4 * c ^ 2 - (a + 2 * b) ^ 2 := by linear_combination (-4 : ℤ) * h
      rw [e]
      exact dvd_sub (dvd_mul_of_dvd_right (dvd_pow hC two_ne_zero) 4) (dvd_pow hP two_ne_zero)
    have hpa : p ∣ 3 ∨ p ∣ a := by
      rcases hp.dvd_or_dvd h3a with h3 | h3
      · exact Or.inl h3
      · exact Or.inr (hp.dvd_of_dvd_pow h3)
    rcases hpa with h3 | ha
    · have hpn : Nat.Prime p.natAbs := Int.prime_iff_natAbs_prime.1 hp
      have hp3 : p.natAbs = 3 := by
        have := Int.natAbs_dvd_natAbs.2 h3
        exact (Nat.prime_dvd_prime_iff_eq hpn Nat.prime_three).1 (by simpa using this)
      have hP3 : (3 : ℤ) ∣ a + 2 * b := by
        rcases (by omega : p = 3 ∨ p = -3) with rfl | rfl
        · exact hP
        · exact (neg_dvd).1 hP
      have hC3 : (3 : ℤ) ∣ c := by
        rcases (by omega : p = 3 ∨ p = -3) with rfl | rfl
        · exact hC
        · exact (neg_dvd).1 hC
      obtain ⟨s, hs⟩ : (3 : ℤ) ∣ a - b := by omega
      have ha' : a = b + 3 * s := by linarith
      subst ha'
      obtain ⟨u, hu⟩ := hC3
      subst hu
      have hb2 : (3 : ℤ) ∣ b ^ 2 := by
        refine ⟨u ^ 2 - b * s - s ^ 2, ?_⟩
        apply Int.eq_of_mul_eq_mul_left (by norm_num : (3 : ℤ) ≠ 0)
        linear_combination (-1 : ℤ) * h
      have hb3 : (3 : ℤ) ∣ b := Int.prime_three.dvd_of_dvd_pow hb2
      exact hcop 3 Int.prime_three (dvd_add hb3 (dvd_mul_right 3 s)) hb3 (dvd_mul_right 3 u)
    · have hb2 : p ∣ b ^ 2 := by
        have e : b ^ 2 = c ^ 2 - a ^ 2 - a * b := by linear_combination (-1 : ℤ) * h
        rw [e]
        exact dvd_sub (dvd_sub (dvd_pow hC two_ne_zero) (dvd_pow ha two_ne_zero)) (dvd_mul_of_dvd_left ha b)
      exact hcop p hp ha (hp.dvd_of_dvd_pow hb2) hC

/-- `c^4 ∣ 3 X^2  ->  c^2 ∣ X` (Beeson's 3-adic paragraph). -/
theorem sq_dvd_of_pow4 (c X : ℤ) (h : c ^ 4 ∣ 3 * X ^ 2) : c ^ 2 ∣ X := by
  obtain ⟨m, hm⟩ := h
  have h1 : c ^ 2 ∣ 3 * X := by
    refine (Int.pow_dvd_pow_iff two_ne_zero).1 ?_
    exact ⟨3 * m, by linear_combination 3 * hm⟩
  obtain ⟨t, ht⟩ := h1
  by_cases h3 : (3 : ℤ) ∣ c
  · obtain ⟨c', rfl⟩ := h3
    have hX : X = 3 * c' ^ 2 * t := by linarith
    subst hX
    by_cases hc : c' = 0
    · subst hc; simp
    · have h27 : (27 : ℤ) * c' ^ 4 ≠ 0 := by positivity
      have ht2 : t ^ 2 = 3 * m := by
        apply mul_left_cancel₀ h27
        linear_combination hm
      obtain ⟨s, hs⟩ := Int.prime_three.dvd_of_dvd_pow (show (3:ℤ) ∣ t ^ 2 from ⟨m, ht2⟩)
      exact ⟨s, by rw [hs]; ring⟩
  · have hco : IsCoprime (c ^ 2) 3 :=
      (((Prime.irreducible Int.prime_three).coprime_iff_not_dvd.2 h3).symm).pow_left
    exact hco.dvd_of_dvd_mul_left ⟨t, by linarith⟩

/-- **Printed Theorem 6, formulas** (algebraic core). -/
theorem theorem6 (a b c N X Y Z : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hN : 0 < N) (hX : 0 < X)
    (h : c ^ 2 = a ^ 2 + a * b + b ^ 2)
    (hcop : ∀ p : ℤ, Prime p → p ∣ a → p ∣ b → p ∣ c → False)
    (h15 : N * b * c ^ 2 = X * Z * (a + 2 * b)) (h16 : N * b * c = Z * Y)
    (h17 : N * c ^ 3 = 3 * X * Y * (a + b)) :
    ∃ k : ℤ, 0 < k ∧ N = 3 * k ^ 2 * (a + 2 * b) * (a + b) ∧ X = k * c ^ 2 ∧
      Y = k * c * (a + 2 * b) ∧ Z = 3 * k * b * (a + b) := by
  have hNbc : 0 < N * b * c := by positivity
  have hcy : c * Y = X * (a + 2 * b) := by
    apply mul_left_cancel₀ hNbc.ne'
    linear_combination Y * h15 - X * (a + 2 * b) * h16
  have h20 : N * c ^ 4 = 3 * X ^ 2 * ((a + 2 * b) * (a + b)) := by
    linear_combination c * h17 + 3 * X * (a + b) * hcy
  have hc1 : IsCoprime (a + b) c := Erdos634.Draft.BeesonOther1206A.lemma21 a b c h hcop
  have hc2 : IsCoprime (a + 2 * b) c := lemma22 a b c h hcop
  have hco : IsCoprime (c ^ 4) ((a + 2 * b) * (a + b)) :=
    (hc2.symm.mul_right hc1.symm).pow_left
  have hdiv : c ^ 4 ∣ 3 * X ^ 2 := hco.dvd_of_dvd_mul_right ⟨N, by linarith⟩
  obtain ⟨k, hk⟩ := sq_dvd_of_pow4 c X hdiv
  have hkpos : 0 < k := by
    by_contra hk0
    have hk0 := not_lt.1 hk0
    have : k * c ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk0 (by positivity)
    nlinarith
  have hc4 : (0 : ℤ) < c ^ 4 := by positivity
  have hk' : X = k * c ^ 2 := by rw [hk]; ring
  have hNf : N = 3 * k ^ 2 * (a + 2 * b) * (a + b) := by
    apply mul_left_cancel₀ hc4.ne'
    subst hk'
    linear_combination h20
  have hYf : Y = k * c * (a + 2 * b) := by
    apply mul_left_cancel₀ hc.ne'
    subst hk'
    linear_combination hcy
  refine ⟨k, hkpos, hNf, hk', hYf, ?_⟩
  have hpos : 0 < k * c * (a + 2 * b) := by positivity
  apply mul_left_cancel₀ hpos.ne'
  subst hNf
  subst hYf
  linear_combination (-1 : ℤ) * h16

/-- Printed bound: `N >= 264`, for ANY integer 120-degree tile (no coprimality needed). -/
theorem bound264 (a b c k : ℤ) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (h : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    264 ≤ 3 * k ^ 2 * (a + 2 * b) * (a + b) := by
  have h88 : 88 ≤ (a + 2 * b) * (a + b) := by
    by_contra hlt
    have hlt := not_le.1 hlt
    have hs : a + b ≤ 9 := by nlinarith
    have ha9 : a ≤ 8 := by omega
    have hb9 : b ≤ 8 := by omega
    have ha1 : 1 ≤ a := ha
    have hb1 : 1 ≤ b := hb
    interval_cases a <;> interval_cases b <;>
      first
      | omega
      | (have h1 : c ≤ 13 := by nlinarith
         have h2 : -13 ≤ c := by nlinarith
         interval_cases c <;> omega)
  have : 1 ≤ k ^ 2 := by nlinarith
  nlinarith

/-! ### Non-vacuity: the real 264-tiling -/

theorem witness_hyps :
    (7:ℤ) ^ 2 = 5 ^ 2 + 5 * 3 + 3 ^ 2 ∧
    (264:ℤ) * 3 * 7 ^ 2 = 49 * 72 * (5 + 2 * 3) ∧ (264:ℤ) * 3 * 7 = 72 * 77 ∧
    (264:ℤ) * 7 ^ 3 = 3 * 49 * 77 * (5 + 3) := by norm_num

/-- The formulas at the 264 tiling, k = 1, tile (5,3,7). -/
theorem witness_theorem6 :
    ∃ k : ℤ, 0 < k ∧ (264:ℤ) = 3 * k ^ 2 * (5 + 2 * 3) * (5 + 3) ∧ (49:ℤ) = k * 7 ^ 2 ∧
      (77:ℤ) = k * 7 * (5 + 2 * 3) ∧ (72:ℤ) = 3 * k * 3 * (5 + 3) :=
  theorem6 5 3 7 264 49 77 72 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by intro p hp h5 h3 _
        have h1 : p ∣ 1 := by
          have := dvd_sub (dvd_mul_of_dvd_right h5 2) (dvd_mul_of_dvd_right h3 3)
          simpa using this
        exact hp.not_dvd_one h1)
    witness_hyps.2.1 witness_hyps.2.2.1 witness_hyps.2.2.2

/-- Link to the certified tiling: target sides are `98 * (49, 72, 77)`. -/
theorem witness_sides :
    R264Tiling.dist2 (R264Tiling.t1 R264Tiling.target) (R264Tiling.t2 R264Tiling.target) = ((4802:Int)*4802, 0) ∧
    R264Tiling.dist2 (R264Tiling.t1 R264Tiling.target) (R264Tiling.t3 R264Tiling.target) = ((7056:Int)*7056, 0) ∧
    R264Tiling.dist2 (R264Tiling.t2 R264Tiling.target) (R264Tiling.t3 R264Tiling.target) = ((7546:Int)*7546, 0) :=
  Erdos634.BeesonOtherRefute11.sides

end Erdos634.Draft.BeesonOther1206Thm6

#print axioms Erdos634.Draft.BeesonOther1206Thm6.lemma22
#print axioms Erdos634.Draft.BeesonOther1206Thm6.theorem6
#print axioms Erdos634.Draft.BeesonOther1206Thm6.bound264
#print axioms Erdos634.Draft.BeesonOther1206Thm6.witness_theorem6
