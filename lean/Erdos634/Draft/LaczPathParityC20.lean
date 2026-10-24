import Erdos634.Draft.LaczPathParityC19

/-!
# Path parity (K), chunk C20: the tiles below `i` with an endpoint at `e` split over the tiling vertices at abscissa `e` (NOTE, UNAUDITED)
Credit: Beeson (Lemma 12), Laczkovich, Beeson-Zhang.
-/

open scoped Classical

namespace Erdos634.Draft.LaczPathParityC

open Erdos634.Geometry

theorem card_endpoint_eq_sum {N : ℕ} (D : Dissection N) (hd : ∀ i, DistinctX (D.tile i)) (i : Fin N) (e : ℝ) :
    (Finset.univ.filter (fun j => Below (D.tile j) (D.tile i) ∧ (xlo (D.tile j) = e ∨ xhi (D.tile j) = e))).card =
      ∑ V ∈ (cornerPts D).filter (fun V => V 0 = e), (Finset.filter (fun j => Below (D.tile j) (D.tile i)) (ExtAt D V)).card := by
  rw [← Finset.card_biUnion]
  · congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, ExtAt]
    constructor
    · rintro ⟨hb, he⟩
      rcases he with he | he
      · obtain ⟨k, hk⟩ := exists_vertex_x_eq_lo (D.tile j)
        exact ⟨(D.tile j).pts k, ⟨mem_cornerPts D j k, by rw [hk, he]⟩,
          ⟨subset_convexHull ℝ _ ⟨k, rfl⟩, Or.inl hk⟩, hb⟩
      · obtain ⟨k, hk⟩ := exists_vertex_x_eq_hi (D.tile j)
        exact ⟨(D.tile j).pts k, ⟨mem_cornerPts D j k, by rw [hk, he]⟩,
          ⟨subset_convexHull ℝ _ ⟨k, rfl⟩, Or.inr hk⟩, hb⟩
    · rintro ⟨V, ⟨-, hV⟩, ⟨-, he⟩, hb⟩
      refine ⟨hb, ?_⟩
      rcases he with he | he
      · left; rw [← he, hV]
      · right; rw [← he, hV]
  · intro V hV V' hV' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hj hj'
    simp only [Finset.mem_filter, Finset.mem_coe, ExtAt, Finset.mem_univ, true_and] at hj hj' hV hV'
    obtain ⟨⟨hjV, hje⟩, -⟩ := hj
    obtain ⟨⟨hjV', hje'⟩, -⟩ := hj'
    apply hne
    have hl := xlo_lt_xhi (D.tile j)
    have hVV : V 0 = V' 0 := hV.2.trans hV'.2.symm
    rcases hje with h | h <;> rcases hje' with h' | h'
    · exact extreme_lo (hd j) hjV hjV' h h'
    · exfalso; linarith
    · exfalso; linarith
    · exact extreme_hi (hd j) hjV hjV' h h'

end Erdos634.Draft.LaczPathParityC

#print axioms Erdos634.Draft.LaczPathParityC.card_endpoint_eq_sum
