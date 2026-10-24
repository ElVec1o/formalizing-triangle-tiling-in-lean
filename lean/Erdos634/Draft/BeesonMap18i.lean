import Mathlib
import Erdos634.Draft.BeesonMap18f

/-!
# Beeson (arXiv 1206.1974 v7) Lemma 11.16, the N = 20 slice (arithmetic part only)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Lemmas 11.2, 11.11, 11.12, 11.14, 11.16), Beeson-Rosu,
Beeson-Zhang, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

NOT the printed Lemma 11.16 (`N != 20` for an integer-sided tile of the family `(alpha, beta, 2 alpha)`): the printed proof
counts boundary tiles with Lemmas 11.8 / 11.9 (geometric, not formalized; 11.9 carries a printed gap, PRINTED_ISSUES.md).
Proved here: the complete list of possible boundary tilings (`BeesonMap18f.pbt`) for `N = 20`:
`pbt 20 (k,m,p,q,r,u,v,w)` iff the tile is `(4,5,6)` (`k = 2`, `m = 3`), `X = a + 2b + c = 20` with `(p,q,r) = (1,2,1)`
(four tiles on the side), and `Y = 30`, i.e. `4u + 5v + 6w = 30`.  Witness: `BeesonMap18f.wit_pbt_20`.
-/

namespace Erdos634.Draft.BeesonMap18i
open Erdos634.Draft.BeesonMap18f

theorem finite_check1 : ∀ m ∈ Finset.Icc (1 : ℤ) 47, 1 ≤ m → m ≤ 12 → ∀ k ∈ Finset.Icc (1 : ℤ) 47,
    ∀ p ∈ Finset.Icc (0 : ℤ) 3, ∀ q ∈ Finset.Icc (1 : ℤ) 4, ∀ r ∈ Finset.Icc (1 : ℤ) 4,
      (k < m ∧ m < 2 * k ∧ Int.gcd k m = 1 ∧ 4 * (p + q + r) < 21 ∧
        (p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k)) ^ 2 = 20 * k ^ 2 * (m ^ 2 - k ^ 2)) →
      k = 2 ∧ m = 3 ∧ p = 1 ∧ q = 2 ∧ r = 1 := by
  decide +kernel

theorem finite_check2 : ∀ m ∈ Finset.Icc (1 : ℤ) 47, 13 ≤ m → m ≤ 24 → ∀ k ∈ Finset.Icc (1 : ℤ) 47,
    ∀ p ∈ Finset.Icc (0 : ℤ) 3, ∀ q ∈ Finset.Icc (1 : ℤ) 4, ∀ r ∈ Finset.Icc (1 : ℤ) 4,
      (k < m ∧ m < 2 * k ∧ Int.gcd k m = 1 ∧ 4 * (p + q + r) < 21 ∧
        (p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k)) ^ 2 = 20 * k ^ 2 * (m ^ 2 - k ^ 2)) →
      k = 2 ∧ m = 3 ∧ p = 1 ∧ q = 2 ∧ r = 1 := by
  decide +kernel

theorem finite_check3 : ∀ m ∈ Finset.Icc (1 : ℤ) 47, 25 ≤ m → m ≤ 36 → ∀ k ∈ Finset.Icc (1 : ℤ) 47,
    ∀ p ∈ Finset.Icc (0 : ℤ) 3, ∀ q ∈ Finset.Icc (1 : ℤ) 4, ∀ r ∈ Finset.Icc (1 : ℤ) 4,
      (k < m ∧ m < 2 * k ∧ Int.gcd k m = 1 ∧ 4 * (p + q + r) < 21 ∧
        (p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k)) ^ 2 = 20 * k ^ 2 * (m ^ 2 - k ^ 2)) →
      k = 2 ∧ m = 3 ∧ p = 1 ∧ q = 2 ∧ r = 1 := by
  decide +kernel

theorem finite_check4 : ∀ m ∈ Finset.Icc (1 : ℤ) 47, 37 ≤ m → m ≤ 47 → ∀ k ∈ Finset.Icc (1 : ℤ) 47,
    ∀ p ∈ Finset.Icc (0 : ℤ) 3, ∀ q ∈ Finset.Icc (1 : ℤ) 4, ∀ r ∈ Finset.Icc (1 : ℤ) 4,
      (k < m ∧ m < 2 * k ∧ Int.gcd k m = 1 ∧ 4 * (p + q + r) < 21 ∧
        (p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k)) ^ 2 = 20 * k ^ 2 * (m ^ 2 - k ^ 2)) →
      k = 2 ∧ m = 3 ∧ p = 1 ∧ q = 2 ∧ r = 1 := by
  decide +kernel

theorem finite_check : ∀ k ∈ Finset.Icc (1 : ℤ) 47, ∀ m ∈ Finset.Icc (1 : ℤ) 47,
    ∀ p ∈ Finset.Icc (0 : ℤ) 4, ∀ q ∈ Finset.Icc (1 : ℤ) 4, ∀ r ∈ Finset.Icc (1 : ℤ) 4,
      (k < m ∧ m < 2 * k ∧ Int.gcd k m = 1 ∧ 4 * (p + q + r) < 21 ∧
        (p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k)) ^ 2 = 20 * k ^ 2 * (m ^ 2 - k ^ 2)) →
      k = 2 ∧ m = 3 ∧ p = 1 ∧ q = 2 ∧ r = 1 := by
  intro k hk m hm p hp q hq r hr h
  have hp3 : p ∈ Finset.Icc (0 : ℤ) 3 := by
    simp only [Finset.mem_Icc] at hp hq hr ⊢; have := h.2.2.2.1; omega
  simp only [Finset.mem_Icc] at hm
  by_cases h1 : m ≤ 12
  · exact finite_check1 m (by simp; omega) (by omega) h1 k hk p hp3 q hq r hr h
  by_cases h2 : m ≤ 24
  · exact finite_check2 m (by simp; omega) (by omega) h2 k hk p hp3 q hq r hr h
  by_cases h3 : m ≤ 36
  · exact finite_check3 m (by simp; omega) (by omega) h3 k hk p hp3 q hq r hr h
  · exact finite_check4 m (by simp; omega) (by omega) (by omega) k hk p hp3 q hq r hr h

/-- **Lemma 11.16, N = 20, arithmetic part**: the possible boundary tilings for `N = 20`. -/
theorem pbt20_iff (k m p q r u v w : ℤ) :
    pbt 20 (k, m, p, q, r, u, v, w) ↔
      (k = 2 ∧ m = 3 ∧ p = 1 ∧ q = 2 ∧ r = 1 ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 4 * u + 5 * v + 6 * w = 30) := by
  constructor
  · rintro ⟨hk, hkm, hm2, hg, hm, hp, hq, hr, hu, hv, hw, h11, hX, hXY⟩
    have hm47 : m ≤ 47 := by norm_num at hm; omega
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := finite_check k (by simp; omega) m (by simp; omega) p
      (by simp; omega) q (by simp; omega) r (by simp; omega) ⟨hkm, hm2, hg, by omega, hX⟩
    refine ⟨rfl, rfl, rfl, rfl, rfl, hu, hv, hw, ?_⟩
    norm_num at hXY
    omega
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, hu, hv, hw, hY⟩
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      hu, hv, hw, by norm_num, by norm_num, ?_⟩
    norm_num
    omega

/-- the representation `X = a + 2b + c`: four boundary tiles, and `X = 20`. -/
theorem pbt20_four_tiles {k m p q r u v w : ℤ} (h : pbt 20 (k, m, p, q, r, u, v, w)) :
    p + q + r = 4 ∧ p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k) = 20 := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := (pbt20_iff _ _ _ _ _ _ _ _).mp h
  norm_num

/-- non-vacuity: the data `(2,3,1,2,1,3,0,3)` of `BeesonMap18f.wit_pbt_20` is in the list. -/
theorem pbt20_witness : pbt 20 (2, 3, 1, 2, 1, 3, 0, 3) :=
  (pbt20_iff _ _ _ _ _ _ _ _).mpr (by norm_num)

#print axioms pbt20_iff
end Erdos634.Draft.BeesonMap18i
