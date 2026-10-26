import Mathlib

/-!
# Beeson-Laczkovich-Zhang, "Solution of Erdos Problem 633" (arXiv 2604.03609 v3): Prop 29, arithmetic part (2)

SUPERSEDED (2026-10-26, audit gap G8): the hypotheses named below (Beeson Thm 4 `hThm4` etc.) are discharged in the unconditional chain `B633NC`..`B633NI`, `B633EG`; this file is kept unchanged as a historical step.

NOTE, UNAUDITED.  Credit: Beeson, Laczkovich, Zhang (statement and printed proof); Beeson (arXiv 1206.2229, Thm 4: `m^2 + N = 2k^2`, used here ONLY as a
HYPOTHESIS `hThm4`, user caution: that paper is not fully trusted); Laczkovich (Thm 2.4, the existence part (1), NOT formalized); Zhang, Beeson-Rosu,
Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.

* `prop29_two`: if `N + M^2 = 2K^2` and `N' + m^2 = 2k^2` with `M = r m`, `K = r k` (`M/K = m/k`, not necessarily in lowest terms), `r > 0`, then `N` is a
  square iff `N'` is a square (the printed "scaling M and K does not affect whether 2K^2 - M^2 is a square").
* Witnesses (tests on known tilings): `(M,K,N) = (2,4,28)` (tile (2,3,4), T = (14,12,16)), `(3,6,63)` (the 63-tiling, T = (21,18,24)), both non-square, matching
  `2k^2 - m^2 = 7`; and the printed triquadratic example `(5,25,1225)`, `1225 = 35^2`, `2k^2 - m^2 = 49 = 7^2`.
* PRINTED SLIP (PRINTED_ISSUES): the Remark after Prop 29 says every tiling in the family has `K | M^2` (Thm 4 of [1]) hence `N = j^2 N_1` with
  `N_1 = k^2 (2k^2 - m^2)`.  For `s = 1/2` (`m = 1`, `k = 2`) this gives `N in {28 j^2}`, but the 63-tiling (a kernel-checked tile count in this project, same
  similarity class `T = (2a, b, a+b)`, tile (2,3,4)) has `N = 63`, which is not `28 j^2`; under the hypothesis `M/K = 1/2` and `N + M^2 = 2K^2` one gets
  `(M,K) = (3,6)` and `K = 6` does not divide `M^2 = 9` (`remark29_K_dvd_fails`).  The correct count in this class is `N = 7 q^2`.  Prop 29 (2) itself is not
  affected (its proof only uses `N = 2k^2 - m^2` and scaling).
* NOT formalized: part (1) (existence of the tiling, Laczkovich Thm 2.4) and Beeson's Thm 4 itself.
-/

namespace Erdos634.Draft.BeesonOther633D

/-- **Prop 29 (2), arithmetic core.** -/
theorem prop29_two {N N' M K m k r : ℕ} (hr : 0 < r) (hM : M = r * m) (hK : K = r * k)
    (hThm4 : N + M ^ 2 = 2 * K ^ 2) (hThm4' : N' + m ^ 2 = 2 * k ^ 2) :
    (∃ w : ℕ, N = w ^ 2) ↔ (∃ w : ℕ, N' = w ^ 2) := by
  have hN : N = r ^ 2 * N' := by
    subst hM hK
    have : r ^ 2 * (N' + m ^ 2) = r ^ 2 * (2 * k ^ 2) := by rw [hThm4']
    nlinarith [this, hThm4]
  have hr2 : 0 < r ^ 2 := by positivity
  constructor
  · rintro ⟨w, hw⟩
    have hd : r ^ 2 ∣ w ^ 2 := ⟨N', by rw [← hw, hN]⟩
    obtain ⟨u, hu⟩ := (Nat.pow_dvd_pow_iff (by norm_num)).mp hd
    refine ⟨u, ?_⟩
    have : r ^ 2 * N' = r ^ 2 * u ^ 2 := by
      calc r ^ 2 * N' = w ^ 2 := by rw [← hN, hw]
        _ = (r * u) ^ 2 := by rw [hu]
        _ = r ^ 2 * u ^ 2 := by ring
    exact Nat.eq_of_mul_eq_mul_left hr2 this
  · rintro ⟨w, hw⟩
    exact ⟨r * w, by rw [hN, hw]; ring⟩

/-- Witness `N = 28`: `(M,K) = (2,4) = 2 * (1,2)`; `N' = 7` not a square, `28` not a square. -/
theorem wit28 : (28 : ℕ) + 2 ^ 2 = 2 * 4 ^ 2 ∧ (7 : ℕ) + 1 ^ 2 = 2 * 2 ^ 2 ∧ ¬ (∃ w : ℕ, (28 : ℕ) = w ^ 2) ∧ ¬ (∃ w : ℕ, (7 : ℕ) = w ^ 2) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;> rintro ⟨w, hw⟩ <;>
    (have : w ≤ 6 := by nlinarith) <;> interval_cases w <;> omega

/-- Witness `N = 63`: `(M,K) = (3,6) = 3 * (1,2)`. -/
theorem wit63 : (63 : ℕ) + 3 ^ 2 = 2 * 6 ^ 2 ∧ ¬ (∃ w : ℕ, (63 : ℕ) = w ^ 2) := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨w, hw⟩
  have : w ≤ 8 := by nlinarith
  interval_cases w <;> omega

/-- The printed triquadratic example `(M,K,N) = (5,25,1225)`: `= 5 * (1,5)`, `2k^2 - m^2 = 49`. -/
theorem wit1225 : (1225 : ℕ) + 5 ^ 2 = 2 * 25 ^ 2 ∧ (49 : ℕ) + 1 ^ 2 = 2 * 5 ^ 2 ∧ (1225 : ℕ) = 35 ^ 2 ∧ (49 : ℕ) = 7 ^ 2 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Control: `prop29_two` applied to the 63 and 1225 witnesses. -/
theorem control63 : ¬ (∃ w : ℕ, (7 : ℕ) = w ^ 2) :=
  (not_congr (prop29_two (N := 63) (N' := 7) (M := 3) (K := 6) (m := 1) (k := 2) (r := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num))).mp wit63.2

theorem control1225 : ∃ w : ℕ, (49 : ℕ) = w ^ 2 :=
  (prop29_two (N := 1225) (N' := 49) (M := 5) (K := 25) (m := 1) (k := 5) (r := 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).mp ⟨35, by norm_num⟩

/-- The printed Remark's `K | M^2` fails for the 63-tiling: `M/K = 1/2` and `N + M^2 = 2 K^2` with `N = 63` force `(M,K) = (3,6)`, and `6 ∤ 9`. -/
theorem remark29_K_dvd_fails {M K : ℕ} (h2 : K = 2 * M) (hThm4 : 63 + M ^ 2 = 2 * K ^ 2) : ¬ K ∣ M ^ 2 := by
  subst h2
  have hM : M = 3 := by nlinarith
  subst hM
  norm_num

/-- Lowest-terms step of the Remark (valid): `r k ∣ (r m)^2` and `gcd (m,k) = 1` give `k ∣ r`. -/
theorem k_dvd_r {m k r : ℕ} (hcop : Nat.Coprime m k) (hr : 0 < r) (h : r * k ∣ (r * m) ^ 2) : k ∣ r := by
  have h1 : k ∣ r * m ^ 2 := by
    have : r * k ∣ r * (r * m ^ 2) := by rw [show r * (r * m ^ 2) = (r * m) ^ 2 by ring]; exact h
    have := Nat.dvd_of_mul_dvd_mul_left hr this
    exact this
  exact (Nat.Coprime.pow_left 2 hcop).symm.dvd_of_dvd_mul_right h1

#print axioms prop29_two
#print axioms wit28
#print axioms wit63
#print axioms control63
#print axioms control1225
#print axioms remark29_K_dvd_fails
#print axioms k_dvd_r

end Erdos634.Draft.BeesonOther633D
