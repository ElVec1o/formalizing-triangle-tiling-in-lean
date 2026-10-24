import Mathlib

/-!
# Beeson-Zhang (arXiv 2604.01314v1), Lemma 3.5, equation (1): the balance identity `C - S = 2 S2 + 1`

NOTE, UNAUDITED.  Credit: Beeson-Zhang (arXiv 2604.01314v1, Sect. 3, Table 2, Table 3, proof of Lemma 3.5), Beeson-Rosu, Zhang,
Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

Printed (proof of Lemma 3.5): "Let S be the number of stars and gamma-stars, S2 the number of double stars, and C the number of centers.
Now let us calculate the number of alpha angles, plus the number of beta angles, minus twice the number of gamma angles. ... A, B, and C
together contribute three each of alpha and beta. ... we get 6 S + 12 S2 - 6 C + 6. Since the total number of alpha is N, the total number of
beta is N, and the total number of gamma is N, we get zero for the grand total. Then S + 2 S2 = C - 1. Therefore (1) C - S = 2 S2 + 1 > 0."

Here: `VT` is the list of the six vertex types of Table 2 (every vertex other than A, B, C is one of them, by the printed classification, which is
not re-proved here); `cnt t` = number of such vertices of type `t`; the corners A, B, C contribute `(3,3,0)` altogether.  The theorem is the pure
counting step: if the totals of alpha, beta and gamma angles are all `N`, then `C - S = 2 S2 + 1` (in `ℤ`), with
`S = stars + gamma-stars`.  NOT here: the geometric facts that the totals are `N` and that the corners contribute `(3,3,0)` (the hypothesis
`hα, hβ, hγ`); these hold for an `N`-tiling of a triangle not similar to the tile.  Witnesses: `wit_one_center` and `wit_star_centers`.
-/

namespace Erdos634.Draft.BeesonZ22

/-- Table 2 vertex types. -/
inductive VT | simple | star | center | dstar | gstar | dsimple
  deriving DecidableEq, Fintype

/-- `(#alpha, #beta, #gamma)` of Table 2. -/
def VT.a : VT → ℕ | .simple => 1 | .star => 3 | .center => 0 | .dstar => 6 | .gstar => 4 | .dsimple => 2
def VT.b : VT → ℕ := VT.a
def VT.g : VT → ℕ | .simple => 1 | .star => 0 | .center => 3 | .dstar => 0 | .gstar => 1 | .dsimple => 2

/-- Table 3. -/
theorem table3 (t : VT) :
    ((t.a + t.b : ℕ) : ℤ) - 2 * t.g =
      match t with
      | .simple => 0 | .star => 6 | .center => -6 | .dstar => 12 | .gstar => 6 | .dsimple => 0 := by
  cases t <;> simp [VT.a, VT.b, VT.g]

/-- Lemma 3.5, equation (1). -/
theorem balance (N : ℕ) (cnt : VT → ℕ)
    (hα : 3 + ∑ t, cnt t * t.a = N) (hβ : 3 + ∑ t, cnt t * t.b = N) (hγ : ∑ t, cnt t * t.g = N) :
    (cnt .center : ℤ) - (cnt .star + cnt .gstar) = 2 * cnt .dstar + 1 := by
  have h : ((3 + ∑ t, cnt t * t.a : ℕ) : ℤ) + ((3 + ∑ t, cnt t * t.b : ℕ) : ℤ)
      - 2 * ((∑ t, cnt t * t.g : ℕ) : ℤ) = 0 := by
    rw [hα, hβ, hγ]; ring
  simp [Fintype.sum_eq_add_sum_compl, Finset.sum_add_distrib] at h
  have e : (Finset.univ : Finset VT) = {.simple, .star, .center, .dstar, .gstar, .dsimple} := by
    ext t; cases t <;> simp
  rw [e] at h
  simp [VT.a, VT.b, VT.g] at h
  push_cast at h
  linarith

/-- Witness: corners + one center, `N = 3`. -/
theorem wit_one_center :
    ∃ cnt : VT → ℕ, (3 + ∑ t, cnt t * t.a = 3) ∧ (3 + ∑ t, cnt t * t.b = 3) ∧ (∑ t, cnt t * t.g = 3) ∧ cnt .center = 1 :=
  ⟨fun t => if t = .center then 1 else 0, by decide, by decide, by decide, by simp⟩

/-- Witness with a star: two centers and one star, `N = 6`; `C - S = 1 = 2*0 + 1`. -/
theorem wit_star_centers :
    ∃ cnt : VT → ℕ, (3 + ∑ t, cnt t * t.a = 6) ∧ (3 + ∑ t, cnt t * t.b = 6) ∧ (∑ t, cnt t * t.g = 6) ∧
      cnt .star = 1 ∧ cnt .center = 2 :=
  ⟨fun t => if t = .center then 2 else if t = .star then 1 else 0, by decide, by decide, by decide, by simp, by simp⟩

#print axioms balance

end Erdos634.Draft.BeesonZ22
