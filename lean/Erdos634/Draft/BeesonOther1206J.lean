import Mathlib
import Erdos634.Draft.BeesonOther1206A
import Erdos634.Draft.BeesonOther1206Thm6

/-!
# Beeson, Triangle tiling V (arXiv 1206.2228v2), Theorem 7 (angles alpha, 2beta, 2alpha+beta), algebraic core

NOTE / UNAUDITED.  2026-10-24.  Credit: Beeson (statement, printed proof); Laczkovich, Zhang, Herdt, Rosu, Paliy
for the surrounding project.  Formalization debt, not progress on the /goal outcomes.

Printed proof of Thm 7 uses the three area equations (22)-(24), Lemma 18, Lemmas 21/22.  It does NOT use TT-V Theorem 1
or Lemma 7 (refuted), so the proof is not void.  (TT-V Theorem 5 DOES use Theorem 1 and Lemma 6, so it is void.)
Scope: the algebraic core from (22)-(24) (the trigonometric derivation of (22)-(24) is not redone).

FINDING (printed gap): from (22)-(24) one gets `N = m^2 (a+b)(2a+b)`, `X = a c m`, `Y = m c (a+b)`,
`Z = m b (2a+b)` for a positive integer `m`.  Beeson asserts `m = 2k` is even (hence `N = 4k^2 ...`, `N >= 352`).  His parity
argument ("b odd, so a is even") is wrong for the tile (3,5,7) (a, b, c all odd), and `m = 1` satisfies (22)-(24) for
(3,5,7) with (N,X,Y,Z) = (88,21,56,55) (`witness_m1`).  So the proved bound here is `N >= 88`; the printed
`4k^2` form and `N >= 342`/`352` are proved only under the extra hypothesis `Even m` (`theorem7_printed`).
-/

namespace Erdos634.Draft.BeesonOther1206J

open Erdos634.Draft.BeesonOther1206A Erdos634.Draft.BeesonOther1206Thm6

theorem theorem7_core (a b c N X Y Z : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hN : 0 < N) (hX : 0 < X)
    (h : c ^ 2 = a ^ 2 + a * b + b ^ 2)
    (hcop : ∀ p : ℤ, Prime p → p ∣ a → p ∣ b → p ∣ c → False)
    (h22 : N * a * c ^ 2 = X * Y * (2 * a + b)) (h23 : N * b * c = Z * Y)
    (h24 : N * a * b * c = X * Z * (a + b)) :
    ∃ m : ℤ, 0 < m ∧ N = m ^ 2 * ((a + b) * (2 * a + b)) ∧ X = a * c * m ∧
      Y = m * c * (a + b) ∧ Z = m * b * (2 * a + b) := by
  have hNc : N * c ≠ 0 := by positivity
  have h1 : a * c * Z = X * b * (2 * a + b) := by
    apply mul_left_cancel₀ hNc
    linear_combination Z * h22 - X * (2 * a + b) * h23
  have h2 : N * a ^ 2 * c ^ 2 = X ^ 2 * ((a + b) * (2 * a + b)) := by
    apply mul_left_cancel₀ hb.ne'
    linear_combination a * c * h24 + X * (a + b) * h1
  have hab : ∀ p : ℤ, Prime p → p ∣ a → p ∣ b → False := fun p hp h1 h2 =>
    hcop p hp h1 h2 (hp.dvd_of_dvd_pow (n := 2) (by
      rw [h]; exact dvd_add (dvd_add (dvd_pow h1 two_ne_zero) (dvd_mul_of_dvd_left h1 _)) (dvd_pow h2 two_ne_zero)))
  have hA : IsCoprime a (a + b) := by
    apply isCoprime_of_prime_dvd
    · rintro ⟨h1, h2⟩; omega
    · intro p hp h1 h2; exact hab p hp h1 (by simpa using dvd_sub h2 h1)
  have hB : IsCoprime a (2 * a + b) := by
    apply isCoprime_of_prime_dvd
    · rintro ⟨h1, h2⟩; omega
    · intro p hp h1 h2
      exact hab p hp h1 (by
        have := dvd_sub h2 (dvd_mul_of_dvd_right h1 2)
        simpa using this)
  have hc1 : IsCoprime (a + b) c := lemma21 a b c h hcop
  have hc2 : IsCoprime (2 * a + b) c :=
    lemma22 b a c (by linarith) (fun p hp h1 h2 h3 => hcop p hp h2 h1 h3)
      |> fun t => by simpa [add_comm, add_left_comm, two_mul] using t
  have hco : IsCoprime ((a * c) ^ 2) ((a + b) * (2 * a + b)) :=
    (((hA.mul_right hB).mul_left (hc1.symm.mul_right hc2.symm))).pow_left
  have hdiv : (a * c) ^ 2 ∣ X ^ 2 := hco.dvd_of_dvd_mul_right ⟨N, by linarith⟩
  obtain ⟨m, hm⟩ := (Int.pow_dvd_pow_iff two_ne_zero).1 hdiv
  have hmpos : 0 < m := by
    by_contra h0
    have h0 := not_lt.1 h0
    have : a * c * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0
    linarith
  have hac : 0 < (a * c) ^ 2 := by positivity
  have hNf : N = m ^ 2 * ((a + b) * (2 * a + b)) := by
    apply mul_left_cancel₀ hac.ne'
    subst hm
    linear_combination h2
  have hYf : Y = m * c * (a + b) := by
    have hp : 0 < a * c * (2 * a + b) * m := by positivity
    apply mul_left_cancel₀ hp.ne'
    subst hm; subst hNf
    linear_combination (-1 : ℤ) * h22
  refine ⟨m, hmpos, hNf, hm, hYf, ?_⟩
  have hp : 0 < m * c * (a + b) := by positivity
  apply mul_left_cancel₀ hp.ne'
  subst hNf; subst hYf
  linear_combination (-1 : ℤ) * h23

/-- `(a+b)(2a+b) >= 88` for every integer 120-degree tile; attained at (3,5,7). -/
theorem bound88 (a b c : ℤ) (ha : 0 < a) (hb : 0 < b)
    (h : c ^ 2 = a ^ 2 + a * b + b ^ 2) : 88 ≤ (a + b) * (2 * a + b) := by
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

theorem theorem7_bound88 (a b c N X Y Z : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hN : 0 < N) (hX : 0 < X)
    (h : c ^ 2 = a ^ 2 + a * b + b ^ 2)
    (hcop : ∀ p : ℤ, Prime p → p ∣ a → p ∣ b → p ∣ c → False)
    (h22 : N * a * c ^ 2 = X * Y * (2 * a + b)) (h23 : N * b * c = Z * Y)
    (h24 : N * a * b * c = X * Z * (a + b)) : 88 ≤ N := by
  obtain ⟨m, hm, hNf, -⟩ := theorem7_core a b c N X Y Z ha hb hc hN hX h hcop h22 h23 h24
  have := bound88 a b c ha hb h
  have : 1 ≤ m ^ 2 := by nlinarith
  rw [hNf]; nlinarith

/-- The printed conclusions (i), (ii), (iii) under the EXTRA hypothesis that `m` is even (not derived from (22)-(24)). -/
theorem theorem7_printed (a b c N X Y Z : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hN : 0 < N) (hX : 0 < X)
    (h : c ^ 2 = a ^ 2 + a * b + b ^ 2)
    (hcop : ∀ p : ℤ, Prime p → p ∣ a → p ∣ b → p ∣ c → False)
    (h22 : N * a * c ^ 2 = X * Y * (2 * a + b)) (h23 : N * b * c = Z * Y)
    (h24 : N * a * b * c = X * Z * (a + b))
    (heven : ∀ m : ℤ, X = a * c * m → Even m) :
    ∃ k : ℤ, 0 < k ∧ N = 4 * k ^ 2 * ((a + b) * (2 * a + b)) ∧ X = 2 * a * c * k ∧
      Y = 2 * k * c * (a + b) ∧ Z = 2 * k * b * (2 * a + b) ∧ 352 ≤ N := by
  obtain ⟨m, hm, hNf, hXf, hYf, hZf⟩ := theorem7_core a b c N X Y Z ha hb hc hN hX h hcop h22 h23 h24
  obtain ⟨k, hk⟩ := heven m hXf
  subst hk
  have hkpos : 0 < k := by omega
  have := bound88 a b c ha hb h
  have : 1 ≤ k ^ 2 := by nlinarith
  refine ⟨k, hkpos, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hNf]; ring
  · rw [hXf]; ring
  · rw [hYf]; ring
  · rw [hZf]; ring
  · rw [hNf]; nlinarith

/-! ### Non-vacuity and the gap -/

theorem witness_m1 : ∃ N X Y Z : ℤ, N = 88 ∧ X = 21 ∧ Y = 56 ∧ Z = 55 ∧
    (7:ℤ) ^ 2 = 3 ^ 2 + 3 * 5 + 5 ^ 2 ∧ N * 3 * 7 ^ 2 = X * Y * (2 * 3 + 5) ∧ N * 5 * 7 = Z * Y ∧
    N * 3 * 5 * 7 = X * Z * (3 + 5) :=
  ⟨88, 21, 56, 55, rfl, rfl, rfl, rfl, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem witness_k1 : ∃ N X Y Z : ℤ, N = 352 ∧ X = 42 ∧ Y = 112 ∧ Z = 110 ∧
    N * 3 * 7 ^ 2 = X * Y * (2 * 3 + 5) ∧ N * 5 * 7 = Z * Y ∧ N * 3 * 5 * 7 = X * Z * (3 + 5) :=
  ⟨352, 42, 112, 110, rfl, rfl, rfl, rfl, by norm_num, by norm_num, by norm_num⟩

theorem witness_core :
    ∃ m : ℤ, 0 < m ∧ (88:ℤ) = m ^ 2 * ((3 + 5) * (2 * 3 + 5)) ∧ (21:ℤ) = 3 * 7 * m :=
  have := theorem7_core 3 5 7 88 21 56 55 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    (by intro p hp h3 h5 _
        have h1 : p ∣ 1 := by
          have := dvd_sub (dvd_mul_of_dvd_right h3 2) h5
          have h6 : p ∣ (2 * 3 - 5 : ℤ) := by simpa using this
          simpa using h6
        exact hp.not_dvd_one h1)
    (by norm_num) (by norm_num) (by norm_num)
  let ⟨m, hm, hN, hX, _⟩ := this
  ⟨m, hm, hN, hX⟩

end Erdos634.Draft.BeesonOther1206J

#print axioms Erdos634.Draft.BeesonOther1206J.theorem7_core
#print axioms Erdos634.Draft.BeesonOther1206J.theorem7_bound88
#print axioms Erdos634.Draft.BeesonOther1206J.theorem7_printed
#print axioms Erdos634.Draft.BeesonOther1206J.witness_core
