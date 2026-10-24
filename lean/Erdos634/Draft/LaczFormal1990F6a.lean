import Erdos634.Draft.LaczFormal1990A

/-!
# Laczkovich 1990, Lemma 3 geometry (blocker B1), part F6a: `Balance` from sums over finsets

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 3).  Combinatorial glue only.
-/

namespace Erdos634.Laczkovich.L1990F6a

open Finset Erdos634.Laczkovich.L1990A

/-- an enumeration of a nonempty finset by `0, ..., card - 1`. -/
theorem exists_enum {ι : Type*} (A : Finset ι) (hA : A.Nonempty) :
    ∃ e : ℕ → ι, (∀ k < A.card, e k ∈ A) ∧ ∀ f : ι → ℝ, ∑ k ∈ range A.card, f (e k) = ∑ i ∈ A, f i := by
  classical
  refine ⟨fun k => if h : k < A.card then ((A.equivFin.symm ⟨k, h⟩ : A) : ι) else hA.choose, ?_, ?_⟩
  · intro k hk
    simp only [dif_pos hk]
    exact (A.equivFin.symm ⟨k, hk⟩).2
  · intro f
    rw [Finset.sum_range]
    have : ∀ k : Fin A.card, (fun k : ℕ => f (if h : k < A.card then ((A.equivFin.symm ⟨k, h⟩ : A) : ι)
        else hA.choose)) (k : ℕ) = f ((A.equivFin.symm k : A) : ι) := by
      intro k
      simp only [dif_pos k.2]
    rw [Finset.sum_congr rfl (fun k _ => this k)]
    rw [Equiv.sum_comp (A.equivFin.symm) (fun a : A => f (a : ι))]
    exact Finset.sum_coe_sort A f

/-- **`Balance` from two finite families.** -/
theorem balance_of_sums {ι₁ ι₂ : Type*} (F : Subfield ℝ) (X : Finset ℝ) (x : ℝ) (A : Finset ι₁) (B : Finset ι₂)
    (hA : A.Nonempty) (hB : B.Nonempty) (y t : ι₁ → ℝ) (z s : ι₂ → ℝ)
    (hy : ∀ i ∈ A, y i ∈ X ∧ y i < x ∧ t i ∈ F ∧ 0 < t i)
    (hz : ∀ j ∈ B, z j ∈ X ∧ x < z j ∧ s j ∈ F ∧ 0 < s j)
    (hsum : ∑ i ∈ A, t i * (x - y i) = ∑ j ∈ B, s j * (z j - x)) : Balance F X x := by
  obtain ⟨e1, he1, hs1⟩ := exists_enum A hA
  obtain ⟨e2, he2, hs2⟩ := exists_enum B hB
  refine ⟨A.card, B.card, fun k => y (e1 k), fun k => z (e2 k), fun k => t (e1 k), fun k => s (e2 k),
    Finset.card_pos.2 hA, Finset.card_pos.2 hB, ?_, ?_, ?_⟩
  · intro i hi; exact hy _ (he1 i hi)
  · intro j hj; exact hz _ (he2 j hj)
  · have h1 := hs1 (fun i => t i * (x - y i))
    have h2 := hs2 (fun j => s j * (z j - x))
    simp only at h1 h2
    rw [h1, h2]; exact hsum

end Erdos634.Laczkovich.L1990F6a
