import Erdos634.Draft.LaczPathParityC6

/-!
# Path parity (K), chunk C7: the stack rank on one vertical line (NOTE, UNAUDITED)

Credit: Michael Beeson (Lemma 12), Laczkovich (DCG 48 (2012)), Beeson-Zhang.  Formalization debt, not progress on /goal.
Route (replaces the wall-count of C6; chosen 2026-10-24): fix a generic direction; on a vertical line the nondegenerate sections
of the tiles are intervals with disjoint interiors, stacked.  `rank k` = number of sections lying wholly below section `k`.
Pure real-line combinatorics, no geometry: consecutive sections have consecutive ranks (this is (A)), and ranks are injective.
The sweep from line to line (even change at a vertex, constant between vertices; this gives (S)) is NOT done.
-/

namespace Erdos634.Draft.LaczPathParityC

open scoped Classical

/-- disjoint interiors of nondegenerate closed intervals `[lo k, hi k]`. -/
structure Stack {ι : Type*} (lo hi : ι → ℝ) : Prop where
  nondeg : ∀ k, lo k < hi k
  disj : ∀ k l, k ≠ l → hi k ≤ lo l ∨ hi l ≤ lo k

variable {ι : Type*} [Fintype ι] {lo hi : ι → ℝ}

/-- number of sections wholly below section `m`. -/
noncomputable def rank (lo hi : ι → ℝ) (m : ι) : ℕ := (Finset.univ.filter (fun k => hi k ≤ lo m)).card

theorem rank_succ_of_adjacent (S : Stack lo hi) {i j : ι} (hij : hi i = lo j) :
    rank lo hi j = rank lo hi i + 1 := by
  unfold rank
  have hij' : i ≠ j := fun h => by subst h; have := S.nondeg i; linarith
  have hset : Finset.univ.filter (fun k => hi k ≤ lo j) = insert i (Finset.univ.filter (fun k => hi k ≤ lo i)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hk
      by_cases hki : k = i
      · exact Or.inl hki
      · right
        rcases S.disj k i hki with h | h
        · exact h
        · have := S.nondeg i; have := S.nondeg k; linarith
    · rintro (rfl | hk)
      · exact hij.le
      · have := S.nondeg i; linarith
  have hnot : i ∉ Finset.univ.filter (fun k => hi k ≤ lo i) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]; exact S.nondeg i
  rw [hset, Finset.card_insert_of_notMem hnot]

/-- ranks of distinct sections are distinct. -/
theorem rank_injective (S : Stack lo hi) : Function.Injective (rank lo hi) := by
  intro k l hkl
  by_contra hne
  rcases S.disj k l hne with h | h
  · -- k below l: everything below k is below l, and k itself too
    have : Finset.univ.filter (fun m => hi m ≤ lo k) ⊂ Finset.univ.filter (fun m => hi m ≤ lo l) := by
      refine Finset.ssubset_iff_of_subset (fun m hm => ?_) |>.2 ⟨k, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        have := S.nondeg k; linarith
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]; exact S.nondeg k
    have := Finset.card_lt_card this
    unfold rank at hkl; omega
  · have : Finset.univ.filter (fun m => hi m ≤ lo l) ⊂ Finset.univ.filter (fun m => hi m ≤ lo k) := by
      refine Finset.ssubset_iff_of_subset (fun m hm => ?_) |>.2 ⟨l, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        have := S.nondeg l; linarith
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]; exact S.nondeg l
    have := Finset.card_lt_card this
    unfold rank at hkl; omega

end Erdos634.Draft.LaczPathParityC

#print axioms Erdos634.Draft.LaczPathParityC.rank_succ_of_adjacent
#print axioms Erdos634.Draft.LaczPathParityC.rank_injective
