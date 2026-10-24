import Mathlib
import Erdos634.Draft.BeesonMap28b
import Erdos634.Draft.BeesonMap30b

/-!
# Beeson map, batch 30c: the arithmetic tails of printed Lemma 55 and of Theorem 41 (R-T41), stated against the exact missing hypotheses

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229v4, Lemma 55), Beeson-Rosu (2607.23453v2, Theorems 37, 41, Lemma 40), Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

* `l55_k_dvd`: the last step of printed Lemma 55.  After gluing the quadratic tilings `ABD`, `BCE` (ratio `l`, `X = mu c = l b`) onto the tiling of `ABC`,
  the coloring number is `M - 2 l`; Theorem 18 (`k` divides the coloring number) gives `2 l - M = k j`; with `k | a`, `k | c`, `gcd(k,b) = 1` and
  `mu c = M (a+c)` one gets `k | M`.  Here `hth18 : 2 l - M = k j` is the Theorem-18 output and `hX : l b = M (a + c)` the two evaluations of `X`.
* `r_t41_of_j1`: R-T41 (Beeson-Rosu Theorem 41) from a real triquadratic `CongruentDissection` (the `BeesonMap28b.triquad_dis` data), with the
  `j = 1` case as the EXPLICIT hypothesis `hJ1` (this is exactly what printed Theorem 41 derives from Lemma 40's gluing + Theorem 37: not in Lean):
  conclusion `j >= 2`, `N = j^2 (2k^2 - m^2)`, `N` not squarefree (hence not prime).
-/

namespace Erdos634.Draft.BeesonMap30c

open Erdos634.Geometry Erdos634.Draft.BeesonMap27c Erdos634.Draft.BeesonMap28b

/-- Printed Lemma 55, last step: `k | a`, `k | c`, `k` coprime to `b`, `l b = M (a + c)` and `2 l - M = k j` give `k | M`. -/
theorem l55_k_dvd (k a b c l M j : ℤ) (hka : k ∣ a) (hkc : k ∣ c) (hkb : IsCoprime k b)
    (hX : l * b = M * (a + c)) (hth18 : 2 * l - M = k * j) : k ∣ M := by
  obtain ⟨a', ha'⟩ := hka
  obtain ⟨c', hc'⟩ := hkc
  have h1 : k ∣ M * b := ⟨2 * M * (a' + c') - j * b, by
    rw [ha', hc'] at hX
    linear_combination (-1 : ℤ) * b * hth18 + 2 * hX⟩
  exact hkb.dvd_of_dvd_mul_right h1

/-- Witness for `l55_k_dvd` (all hypotheses satisfied): `k = 2`, `(a,b,c) = (2,3,4)`, `M = 2`, `l = 4`... check `l b = M (a+c)`: `12 = 2*6`;
`2 l - M = 6 = 2*3`. -/
theorem l55_wit : (2 : ℤ) ∣ 2 ∧ (2 : ℤ) ∣ 4 ∧ IsCoprime (2 : ℤ) 3 ∧ (4 : ℤ) * 3 = 2 * (2 + 4) ∧ 2 * 4 - 2 = (2 : ℤ) * 3 ∧ (2 : ℤ) ∣ 2 :=
  ⟨by norm_num, by norm_num, ⟨-1, 1, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩

theorem l55_wit_apply : (2 : ℤ) ∣ 2 :=
  l55_k_dvd 2 2 3 4 4 2 3 (by norm_num) (by norm_num) ⟨-1, 1, by norm_num⟩ (by norm_num) (by norm_num)

variable {N : ℕ}

/-- **R-T41** from a real dissection, with the `j = 1` case as an explicit hypothesis. -/
theorem r_t41_of_j1 (D : CongruentDissection N) {α β a b c : ℝ} (hrel : 3 * α + 2 * β = Real.pi)
    (hd : D.model.ThreeAlphaData α β a b c)
    (hP0 : D.target.angleAt 0 = 2 * α) (hP1 : D.target.angleAt 1 = β) (hP2 : D.target.angleAt 2 = α + β)
    (hns : ¬ Erdos634.BeesonColoring.Triple3 (2 * α) β (α + β) α β (2 * α + β))
    (hJ1 : ∀ M K : ℕ, M ^ 2 + N = 2 * K ^ 2 → Nat.gcd M K = 1 → False) :
    ∃ j m k : ℤ, 2 ≤ j ∧ (N : ℤ) = j ^ 2 * (2 * k ^ 2 - m ^ 2) ∧ ¬ Squarefree N := by
  obtain ⟨M, K, hM, hK, hlt, heq, -, -, -, -, -, -, -, -, j, m, k, hcop, hj, hm, hk, hMj, hKj, hNj, -⟩ :=
    triquad_dis D hrel hd hP0 hP1 hP2 hns
  have hj2 : 2 ≤ j := by
    by_contra hlt2
    have hj1 : j = 1 := by omega
    subst hj1
    apply hJ1 M K heq
    have h := Int.isCoprime_iff_gcd_eq_one.mp hcop
    rw [one_mul] at hMj hKj
    rw [← Int.gcd_natCast_natCast, hMj, hKj]
    exact h
  refine ⟨j, m, k, hj2, hNj, ?_⟩
  lift j to ℕ using (by omega)
  intro hsq
  have hdvd : j * j ∣ N := by
    have : ((j * j : ℕ) : ℤ) ∣ (N : ℤ) := ⟨2 * k ^ 2 - m ^ 2, by rw [hNj]; push_cast; ring⟩
    exact_mod_cast this
  have hu := hsq j hdvd
  rw [Nat.isUnit_iff] at hu
  omega

/-- Corollary (the prime case of R-T41): a prime `N` has no such dissection given the `j = 1` exclusion. -/
theorem r_t41_prime (D : CongruentDissection N) {α β a b c : ℝ} (hrel : 3 * α + 2 * β = Real.pi)
    (hd : D.model.ThreeAlphaData α β a b c)
    (hP0 : D.target.angleAt 0 = 2 * α) (hP1 : D.target.angleAt 1 = β) (hP2 : D.target.angleAt 2 = α + β)
    (hns : ¬ Erdos634.BeesonColoring.Triple3 (2 * α) β (α + β) α β (2 * α + β))
    (hJ1 : ∀ M K : ℕ, M ^ 2 + N = 2 * K ^ 2 → Nat.gcd M K = 1 → False) (hN : N.Prime) : False := by
  obtain ⟨-, -, -, -, -, hsq⟩ := r_t41_of_j1 D hrel hd hP0 hP1 hP2 hns hJ1
  exact hsq hN.squarefree

#print axioms Erdos634.Draft.BeesonMap30c.r_t41_of_j1
#print axioms Erdos634.Draft.BeesonMap30c.l55_k_dvd

end Erdos634.Draft.BeesonMap30c
