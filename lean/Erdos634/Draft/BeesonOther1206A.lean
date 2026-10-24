-- Draft/BeesonOther1206A.lean -- Beeson, "Triangle tiling V: tilings of an isosceles triangle ... 120 degree
-- tile" (arXiv 1206.2228v2), Tier-1 arithmetic/trigonometric lemmas: Lemma 3, 5, 18, 19, 21, 29.
-- Credit: Beeson (statements and printed proofs); Laczkovich, Zhang, Herdt, Rosu, Paliy for the
-- surrounding project.  NOTE / UNAUDITED.  Written 2026-10-24.
-- Control: the tile (3,5,7) (c^2 = a^2+ab+b^2, 49 = 9+25+15), the tile of our N = 143 tiling of (39,49,55).
-- Printed issue (PRINTED_ISSUES): the proof of Lemma 3 states the discriminant as c^2 - 3a^2; it is
-- 4c^2 - 3a^2.  The STATEMENT is true, and the correct argument gives the sharper bound 4c <= 3a^2+1
-- (equality at (3,5,7)); the printed bound c <= (3a^2+1)/2 follows.
-- Not used: TT-V Theorem 1 / Lemma 7 (SUSPECT, refuted by N = 99, 126, 240, 264).
import Mathlib

namespace Erdos634.Draft.BeesonOther1206A

open Real

/-! ### Lemma 3 -/

theorem lemma3 (a b c : ℤ) (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    (h : c ^ 2 = a ^ 2 + b ^ 2 + a * b) :
    3 ≤ a ∧ 5 ≤ b ∧ (a = 3 → b = 5 ∧ c = 7) ∧ 2 * c ≤ 3 * a ^ 2 + 1 ∧ 4 * c ≤ 3 * a ^ 2 + 1 := by
  have hb : 0 < b := by omega
  have key : (2 * c - 2 * b - a) * (2 * c + 2 * b + a) = 3 * a ^ 2 := by linear_combination 4 * h
  have hy : 0 < 2 * c + 2 * b + a := by omega
  have hx : 0 < 2 * c - 2 * b - a := by
    by_contra hx
    push Not at hx
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hx (by omega : (0:ℤ) ≤ 0), sq_nonneg a]
  have h4 : 4 * c ≤ 3 * a ^ 2 + 1 := by
    nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ 2 * c - 2 * b - a - 1) (by omega : (0:ℤ) ≤ 2 * c + 2 * b + a - 1)]
  have hbc : b < c := by nlinarith
  rcases (by omega : a ≤ 3 ∨ 4 ≤ a) with h3 | h3
  · have hc7 : c ≤ 7 := by nlinarith
    interval_cases a <;> interval_cases c <;> interval_cases b <;>
      first | (exfalso; revert h; norm_num; done) | decide
  · refine ⟨by omega, by omega, fun h' => by omega, by linarith, h4⟩

/-! ### Lemma 5 -/

lemma zmod16_key : ∀ k l j : ZMod 16,
    (2 * k + 1) ^ 2 + (2 * l + 1) ^ 2 + (2 * k + 1) * (2 * l + 1) = (2 * j + 1) ^ 2 →
    (2 * k + 1) + (2 * l + 1) = 0 ∨ (2 * k + 1) + (2 * l + 1) = 8 := by decide +kernel

/-- Lemma 5 (coprimality is not needed for the congruence). -/
theorem lemma5 (a b c : ℤ) (ha : Odd a) (hb : Odd b) (hc : Odd c)
    (h : c ^ 2 = a ^ 2 + b ^ 2 + a * b) : (a + b) % 8 = 0 := by
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨l, rfl⟩ := hb
  obtain ⟨j, rfl⟩ := hc
  have h2 := congrArg (Int.cast : ℤ → ZMod 16) h
  push_cast at h2
  rcases zmod16_key k l j (by linear_combination (-1 : ZMod 16) * h2) with h3 | h3
  · have h4 : (((2 * k + 1 + (2 * l + 1) : ℤ)) : ZMod 16) = 0 := by
      push_cast; linear_combination h3
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).1 h4
    omega
  · have h4 : (((2 * k + 1 + (2 * l + 1) - 8 : ℤ)) : ZMod 16) = 0 := by
      push_cast; linear_combination h3
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).1 h4
    omega

theorem lemma5_residues (a b c : ℤ) (ha : Odd a) (hb : Odd b) (hc : Odd c)
    (h : c ^ 2 = a ^ 2 + b ^ 2 + a * b) :
    (a % 8 = 3 → b % 8 = 5) ∧ (a % 8 = 1 → b % 8 = 7) := by
  have := lemma5 a b c ha hb hc h
  constructor <;> intro h' <;> omega

/-! ### Lemmas 18, 19 -/

lemma eq_of_sq' {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u ^ 2 = v ^ 2) : u = v := by
  have := (sq_eq_sq_iff_abs_eq_abs u v).1 h
  rwa [abs_of_nonneg hu, abs_of_nonneg hv] at this

/-- Lemma 18: the small angle `β` (opposite `b`) of a triangle with a 120 degree angle; the law of
sines is the hypothesis `hsin` (`sin 120 = √3/2`). -/
theorem lemma18 (a b c β : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : c ^ 2 = a ^ 2 + a * b + b ^ 2) (hβ0 : 0 < β) (hβ : β < π / 2)
    (hsin : sin β = b / c * (√3 / 2)) : cos β = (b + 2 * a) / (2 * c) := by
  have hcos0 : 0 ≤ cos β := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hβ.le⟩
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : sin β ^ 2 = 3 * b ^ 2 / (4 * c ^ 2) := by
    rw [hsin, mul_pow, div_pow, div_pow, h3]; ring
  have e : (b + 2 * a) ^ 2 = 4 * c ^ 2 - 3 * b ^ 2 := by linear_combination (-4 : ℝ) * h
  have h2 : cos β ^ 2 = ((b + 2 * a) / (2 * c)) ^ 2 := by
    have := sin_sq_add_cos_sq β
    have e2 : cos β ^ 2 = 1 - sin β ^ 2 := by linarith
    rw [e2, hs, div_pow, e]
    field_simp
    ring
  exact eq_of_sq' hcos0 (by positivity) h2

theorem lemma19 (a b c β : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : c ^ 2 = a ^ 2 + a * b + b ^ 2) (hβ0 : 0 < β) (hβ : β < π / 2)
    (hsin : sin β = b / c * (√3 / 2)) :
    sin (π / 3 + 2 * β) = a * (a + 2 * b) * √3 / (2 * c ^ 2) := by
  have hcos := lemma18 a b c β ha hb hc h hβ0 hβ hsin
  rw [sin_add, cos_two_mul, sin_two_mul, sin_pi_div_three, cos_pi_div_three, hsin, hcos]
  have hc0 : c ≠ 0 := hc.ne'
  have e : a ^ 2 + a * b + b ^ 2 = c ^ 2 := h.symm
  have key : √3 / 2 * (2 * ((b + 2 * a) / (2 * c)) ^ 2 - 1) + 1 / 2 * (2 * (b / c * (√3 / 2)) * ((b + 2 * a) / (2 * c)))
      - a * (a + 2 * b) * √3 / (2 * c ^ 2) = -(√3 / (2 * c ^ 2)) * (c ^ 2 - (a ^ 2 + a * b + b ^ 2)) := by
    field_simp
    ring
  have : c ^ 2 - (a ^ 2 + a * b + b ^ 2) = 0 := by linarith
  rw [this, mul_zero] at key
  linarith

/-! ### Lemmas 21, 29 (coprimality; "no common factor" is the prime-divisor form) -/

theorem lemma21 (a b c : ℤ) (h : c ^ 2 = a ^ 2 + a * b + b ^ 2)
    (hcop : ∀ p : ℤ, Prime p → p ∣ a → p ∣ b → p ∣ c → False) : IsCoprime (a + b) c := by
  apply isCoprime_of_prime_dvd
  · rintro ⟨h1, h2⟩
    subst h2
    have hb : b = -a := by linarith
    subst hb
    have ha : a = 0 := by nlinarith [sq_nonneg a]
    subst ha
    exact hcop 2 Int.prime_two (by simp) (by simp) (by simp)
  · intro p hp hp1 hp2
    have hab : p ∣ a * b := by
      have e : a * b = (a + b) ^ 2 - c ^ 2 := by linear_combination h
      rw [e]
      exact dvd_sub (dvd_pow hp1 two_ne_zero) (dvd_pow hp2 two_ne_zero)
    rcases hp.dvd_or_dvd hab with ha | hb
    · exact hcop p hp ha (by simpa using dvd_sub hp1 ha) hp2
    · exact hcop p hp (by simpa using dvd_sub hp1 hb) hb hp2

theorem lemma29 (a b c : ℤ) (h : c ^ 2 = a ^ 2 + a * b + b ^ 2)
    (hcop : ∀ p : ℤ, Prime p → p ∣ a → p ∣ b → p ∣ c → False) :
    IsCoprime (a + 2 * b) (2 * a + b) := by
  apply isCoprime_of_prime_dvd
  · rintro ⟨h1, h2⟩
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    have hc : c = 0 := by simpa using h
    subst hc
    exact hcop 2 Int.prime_two (by simp) (by simp) (by simp)
  · intro p hp hP hQ
    have h3a : p ∣ 3 * a := by
      have := dvd_sub (dvd_mul_of_dvd_right hQ 2) hP
      convert this using 1; ring
    rcases hp.dvd_or_dvd h3a with h3 | ha
    · have hpn : Nat.Prime p.natAbs := Int.prime_iff_natAbs_prime.1 hp
      have hp3 : p.natAbs = 3 := by
        have := Int.natAbs_dvd_natAbs.2 h3
        exact (Nat.prime_dvd_prime_iff_eq hpn Nat.prime_three).1 (by simpa using this)
      have hP3 : (3 : ℤ) ∣ a + 2 * b := by
        rcases (by omega : p = 3 ∨ p = -3) with rfl | rfl
        · exact hP
        · exact (neg_dvd).1 hP
      have hQ3 : (3 : ℤ) ∣ 2 * a + b := by
        rcases (by omega : p = 3 ∨ p = -3) with rfl | rfl
        · exact hQ
        · exact (neg_dvd).1 hQ
      obtain ⟨s, hs⟩ : (3 : ℤ) ∣ a - b := by omega
      have ha' : a = b + 3 * s := by linarith
      subst ha'
      have h3c : (3 : ℤ) ∣ c ^ 2 := ⟨b ^ 2 + 3 * b * s + 3 * s ^ 2, by linear_combination h⟩
      obtain ⟨u, hu⟩ := Int.prime_three.dvd_of_dvd_pow h3c
      subst hu
      have hb2 : (3 : ℤ) ∣ b ^ 2 := by
        refine ⟨u ^ 2 - b * s - s ^ 2, ?_⟩
        apply Int.eq_of_mul_eq_mul_left (by norm_num : (3 : ℤ) ≠ 0)
        linear_combination (-1 : ℤ) * h
      have hb3 : (3 : ℤ) ∣ b := Int.prime_three.dvd_of_dvd_pow hb2
      exact hcop 3 Int.prime_three (dvd_add hb3 (dvd_mul_right 3 s)) hb3 (dvd_mul_right 3 u)
    · have hb : p ∣ b := by simpa using dvd_sub hQ (dvd_mul_of_dvd_right ha 2)
      have hc : p ∣ c := hp.dvd_of_dvd_pow (n := 2) (by
        rw [h]
        exact dvd_add (dvd_add (dvd_pow ha two_ne_zero) (dvd_mul_of_dvd_left ha b))
          (dvd_pow hb two_ne_zero))
      exact hcop p hp ha hb hc

/-! ### Witnesses: the tile (3,5,7) of the N = 143 tiling -/

lemma cop357 : ∀ p : ℤ, Prime p → p ∣ 3 → p ∣ 5 → p ∣ 7 → False := by
  intro p hp h3 h5 _
  have h1 : p ∣ (2 * 3 - 5 : ℤ) := dvd_sub (dvd_mul_of_dvd_right h3 2) h5
  norm_num at h1
  exact hp.not_unit (isUnit_of_dvd_one h1)

example : 3 ≤ (3:ℤ) ∧ 5 ≤ (5:ℤ) ∧ (((3:ℤ) = 3) → (5:ℤ) = 5 ∧ (7:ℤ) = 7) ∧ 2 * (7:ℤ) ≤ 3 * 3 ^ 2 + 1
    ∧ 4 * (7:ℤ) ≤ 3 * 3 ^ 2 + 1 := lemma3 3 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : ((3:ℤ) + 5) % 8 = 0 :=
  lemma5 3 5 7 ⟨1, by norm_num⟩ ⟨2, by norm_num⟩ ⟨3, by norm_num⟩ (by norm_num)

example : IsCoprime ((3:ℤ) + 5) 7 := lemma21 3 5 7 (by norm_num) cop357
example : IsCoprime ((3:ℤ) + 2 * 5) (2 * 3 + 5) := lemma29 3 5 7 (by norm_num) cop357

/-- Hypotheses of Lemma 18/19 are satisfiable: tile (3,5,7), `β = arccos (11/14)`. -/
theorem witness_hyps :
    (0 : ℝ) < arccos (11 / 14) ∧ arccos (11 / 14) < π / 2 ∧
    sin (arccos (11 / 14)) = (5 : ℝ) / 7 * (√3 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · exact arccos_pos.2 (by norm_num)
  · exact arccos_lt_pi_div_two.2 (by norm_num)
  · rw [sin_arccos]
    rw [show (1 - (11 / 14 : ℝ) ^ 2) = (5 / 14) ^ 2 * 3 by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    ring

example : sin (π / 3 + 2 * arccos (11 / 14)) = 3 * (3 + 2 * 5) * √3 / (2 * 7 ^ 2) := by
  obtain ⟨h0, h1, h2⟩ := witness_hyps
  exact lemma19 3 5 7 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) h0 h1 h2

end Erdos634.Draft.BeesonOther1206A

#print axioms Erdos634.Draft.BeesonOther1206A.lemma3
#print axioms Erdos634.Draft.BeesonOther1206A.lemma5
#print axioms Erdos634.Draft.BeesonOther1206A.lemma18
#print axioms Erdos634.Draft.BeesonOther1206A.lemma19
#print axioms Erdos634.Draft.BeesonOther1206A.lemma21
#print axioms Erdos634.Draft.BeesonOther1206A.lemma29
#print axioms Erdos634.Draft.BeesonOther1206A.witness_hyps
