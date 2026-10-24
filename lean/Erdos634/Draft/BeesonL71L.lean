import Erdos634.Draft.BeesonL71I
import Erdos634.Draft.BeesonL71K

/-!
# Beeson 1206.1974 v7, Lemma 7.1, chunk L: counting the tile types in the half-fan

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.1), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`counts`: tiles `i in S` tagged by a model corner `tag i in Fin 3`; `f i` the tile angle (`A` at `kR+1`, `B` at `kR+2`, `R` at `kR`).  Then
`sum f = x A + y B + z R` and the number of non-`kR` tiles is `x + y`.
-/

open Finset

namespace Erdos634.Draft.BeesonL71

theorem counts (S : Finset ℕ) (tag : ℕ → Fin 3) (kR : Fin 3) (f : ℕ → ℝ) (A B R : ℝ)
    (h1 : ∀ i ∈ S, tag i = kR + 1 → f i = A) (h2 : ∀ i ∈ S, tag i = kR + 2 → f i = B) (h3 : ∀ i ∈ S, tag i = kR → f i = R) :
    ∃ x y z : ℕ, ∑ i ∈ S, f i = x * A + y * B + z * R ∧
      ∑ i ∈ S, Erdos634.BeesonL71.b2n (decide (tag i ≠ kR)) = x + y := by
  classical
  have hk3 : ∀ k : Fin 3, k = kR ∨ k = kR + 1 ∨ k = kR + 2 :=
    fun k => (by decide : ∀ k kR : Fin 3, k = kR ∨ k = kR + 1 ∨ k = kR + 2) k kR
  refine ⟨(S.filter (fun i => tag i = kR + 1)).card, (S.filter (fun i => tag i = kR + 2)).card,
    (S.filter (fun i => tag i = kR)).card, ?_, ?_⟩
  · have : ∀ i ∈ S, f i = (if tag i = kR + 1 then A else 0) + (if tag i = kR + 2 then B else 0) + (if tag i = kR then R else 0) := by
      intro i hi
      have n1 : kR + 1 ≠ kR := (by decide : ∀ k : Fin 3, k + 1 ≠ k) kR
      have n2 : kR + 2 ≠ kR := (by decide : ∀ k : Fin 3, k + 2 ≠ k) kR
      have n3 : kR + 1 ≠ kR + 2 := (by decide : ∀ k : Fin 3, k + 1 ≠ k + 2) kR
      rcases hk3 (tag i) with h | h | h
      · simp [h, n1.symm, n2.symm, h3 i hi h]
      · simp [h, n1, n3, h1 i hi h]
      · simp [h, n2, n3.symm, h2 i hi h]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  · have : ∀ i ∈ S, Erdos634.BeesonL71.b2n (decide (tag i ≠ kR)) = (if tag i = kR + 1 then 1 else 0) + (if tag i = kR + 2 then 1 else 0) := by
      intro i hi
      have n1 : kR + 1 ≠ kR := (by decide : ∀ k : Fin 3, k + 1 ≠ k) kR
      have n2 : kR + 2 ≠ kR := (by decide : ∀ k : Fin 3, k + 2 ≠ k) kR
      have n3 : kR + 1 ≠ kR + 2 := (by decide : ∀ k : Fin 3, k + 1 ≠ k + 2) kR
      rcases hk3 (tag i) with h | h | h
      · simp [h, n1.symm, n2.symm, Erdos634.BeesonL71.b2n]
      · simp [h, n1, n3, Erdos634.BeesonL71.b2n]
      · simp [h, n2, n3.symm, Erdos634.BeesonL71.b2n]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
    simp only [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]

end Erdos634.Draft.BeesonL71

#print axioms Erdos634.Draft.BeesonL71.counts
