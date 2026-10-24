import Mathlib
import Erdos634.Draft.BeesonRow4A

/-!
# Beeson, "Tilings of an isosceles triangle" (arXiv 1206.1974 v7), Lemma 4.3, second part

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Lemma 4.3; the printed proof cites [12] Thm 3.9),
Beeson-Rosu, Beeson-Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.  Pure algebra, no tiling.

Printed: "If both `cos θ` and `sin θ` have degree 1 or 2 over `Q`, then `n` is 6, 8, or 12."
`lemma43_both` proves: then `n ∈ {1,2,3,4,6,8,12}`.  PRINT ERROR (same as the first part): `n = 1,2,3,4` are omitted although
`cos`, `sin` have degree <= 2 there (`wit_n3`: `n = 3` has `cos = -1/2`, `sin = √3/2`).
Route (replaces the printed appeal to the second half of [12] Thm 3.9): `sin θ = cos(2 k π / 20)` with `gcd(k, 20) = 1`
for `n = 5, 10`, so `phi(20) = 8 > 4` contradicts `lemma43_totient`.
-/

namespace Erdos634.Draft.BeesonMap18a

open Erdos634.Draft.BeesonRow4A

theorem no_cos_n20 (k : ℕ) (hk : Nat.Coprime k 20) {x : ℝ} (hx : x = Real.cos (2 * k * Real.pi / (20 : ℕ)))
    (hint : IsIntegral ℚ x) (hdeg : (minpoly ℚ x).natDegree ≤ 2) : False := by
  subst hx
  have := lemma43_totient k 20 (by norm_num) hk hint hdeg
  have h8 : Nat.totient 20 = 8 := by decide
  omega

/-- `cos (2 (z) π / 20)` with `z` an integer, as the cosine of `2 |z| π / 20`. -/
theorem cos_natAbs (z : ℤ) :
    Real.cos (2 * (z.natAbs : ℕ) * Real.pi / (20 : ℕ)) = Real.cos (2 * (z : ℝ) * Real.pi / 20) := by
  have e : (2 * ((z.natAbs : ℕ) : ℝ) * Real.pi / ((20 : ℕ) : ℝ)) = |2 * (z : ℝ) * Real.pi / 20| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    push_cast
    rw [abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos]
    norm_num
  rw [e, Real.cos_abs]

theorem not_sin_n5 (m : ℕ) (hcop : Nat.Coprime m 5) (hint : IsIntegral ℚ (Real.sin (2 * m * Real.pi / (5 : ℕ))))
    (hdeg : (minpoly ℚ (Real.sin (2 * m * Real.pi / (5 : ℕ)))).natDegree ≤ 2) : False := by
  have h5 : ¬ 5 ∣ m := fun h => by
    have := Nat.Coprime.coprime_dvd_left h hcop
    norm_num at this
  set z : ℤ := 5 - 4 * (m : ℤ) with hz
  have hcos : Real.sin (2 * m * Real.pi / (5 : ℕ)) = Real.cos (2 * ((z.natAbs : ℕ)) * Real.pi / (20 : ℕ)) := by
    rw [cos_natAbs, hz, ← Real.cos_pi_div_two_sub]
    congr 1
    push_cast
    ring
  have hk : Nat.Coprime z.natAbs 20 := by
    have h20 : (20:ℕ) = 4 * 5 := by norm_num
    rw [h20, Nat.coprime_mul_iff_right]
    refine ⟨?_, ?_⟩
    · have h2 : Nat.Coprime z.natAbs 2 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
      simpa using Nat.Coprime.pow_right 2 h2
    · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by norm_num)]; omega
  exact no_cos_n20 _ hk hcos hint hdeg

theorem not_sin_n10 (m : ℕ) (hcop : Nat.Coprime m 10) (hint : IsIntegral ℚ (Real.sin (2 * m * Real.pi / (10 : ℕ))))
    (hdeg : (minpoly ℚ (Real.sin (2 * m * Real.pi / (10 : ℕ)))).natDegree ≤ 2) : False := by
  have h5 : ¬ 5 ∣ m := fun h => by
    have := Nat.Coprime.coprime_dvd_left h (Nat.Coprime.coprime_dvd_right (show 5 ∣ 10 by norm_num) hcop)
    norm_num at this
  have h2 : ¬ 2 ∣ m := fun h => by
    have := Nat.Coprime.coprime_dvd_left h (Nat.Coprime.coprime_dvd_right (show 2 ∣ 10 by norm_num) hcop)
    norm_num at this
  set z : ℤ := 5 - 2 * (m : ℤ) with hz
  have hcos : Real.sin (2 * m * Real.pi / (10 : ℕ)) = Real.cos (2 * ((z.natAbs : ℕ)) * Real.pi / (20 : ℕ)) := by
    rw [cos_natAbs, hz, ← Real.cos_pi_div_two_sub]
    congr 1
    push_cast
    ring
  have hk : Nat.Coprime z.natAbs 20 := by
    have h20 : (20:ℕ) = 4 * 5 := by norm_num
    rw [h20, Nat.coprime_mul_iff_right]
    refine ⟨?_, ?_⟩
    · have h2' : Nat.Coprime z.natAbs 2 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
      simpa using Nat.Coprime.pow_right 2 h2'
    · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by norm_num)]; omega
  exact no_cos_n20 _ hk hcos hint hdeg

/-- **Beeson 1206.1974 v7 Lemma 4.3, second part.**  `cos θ` and `sin θ` both algebraic of degree `<= 2` ⇒ `n ∈ {1,2,3,4,6,8,12}`
(printed `{6,8,12}` omits `1,2,3,4`). -/
theorem lemma43_both (m n : ℕ) (hn : 0 < n) (hcop : Nat.Coprime m n)
    (hci : IsIntegral ℚ (Real.cos (2 * m * Real.pi / n)))
    (hcd : (minpoly ℚ (Real.cos (2 * m * Real.pi / n))).natDegree ≤ 2)
    (hsi : IsIntegral ℚ (Real.sin (2 * m * Real.pi / n)))
    (hsd : (minpoly ℚ (Real.sin (2 * m * Real.pi / n))).natDegree ≤ 2) :
    n ∈ [1, 2, 3, 4, 6, 8, 12] := by
  have hl := lemma43_list m n hn hcop hci hcd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
  rcases hl with h | h | h | h | h | h | h | h | h
  all_goals first
    | omega
    | (subst h; exact (not_sin_n5 m hcop hsi hsd).elim)
    | (subst h; exact (not_sin_n10 m hcop hsi hsd).elim)

/-- witness: `n = 3`, `m = 1`: `cos = -1/2` (degree 1) and `sin = √3/2` (degree 2), so the hypotheses are satisfiable and
`n = 3` is not excluded (print error). -/
theorem wit_n3 : Real.cos (2 * (1:ℕ) * Real.pi / (3:ℕ)) = -1/2 ∧ Real.sin (2 * (1:ℕ) * Real.pi / (3:ℕ)) = Real.sqrt 3 / 2 := by
  have e : (2 * ((1:ℕ):ℝ) * Real.pi / ((3:ℕ):ℝ)) = Real.pi - Real.pi / 3 := by push_cast; ring
  rw [e, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  constructor <;> ring

end Erdos634.Draft.BeesonMap18a
