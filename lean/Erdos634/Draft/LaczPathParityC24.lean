import Erdos634.Draft.LaczPathParityC23

/-!
# Path parity (K), chunk C24: counts at a vertex (NOTE, UNAUDITED).  Credit: Beeson (Lemma 12), Laczkovich, Beeson-Zhang.
`mid_card`: `|MidAt V| = [Up V] + [Down V]`.  `atV_card_eq`: `|AtV| = |ExtAt| + |MidAt|`.
-/

open scoped Classical

namespace Erdos634.Draft.LaczPathParityC

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph

theorem mid_card {N : ℕ} (D : Dissection N) (hd : ∀ i, DistinctX (D.tile i)) {V : Plane} (hV : V ∈ cornerPts D) :
    (MidAt D V).card = (if Up D V then 1 else 0) + (if Down D V then 1 else 0) := by
  have hVt : V ∈ D.target.carrier := by
    obtain ⟨m, -, hm⟩ := Finset.mem_biUnion.mp hV
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hm
    rw [← hk]; exact tile_sub_target D m (subset_convexHull ℝ _ ⟨k, rfl⟩)
  set U := (MidAt D V).filter (fun j => ∃ Q ∈ (D.tile j).carrier, Q 0 = V 0 ∧ V 1 < Q 1) with hU
  set Dn := (MidAt D V).filter (fun j => ∃ Q ∈ (D.tile j).carrier, Q 0 = V 0 ∧ Q 1 < V 1) with hDn
  have hdisj : Disjoint U Dn := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [hU, hDn, Finset.mem_filter] at h1 h2
    exact mid_not_both D hV h1.1 h1.2 h2.2
  have hunion : MidAt D V = U ∪ Dn := by
    ext j
    simp only [hU, hDn, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hj
      rcases mid_up_or_down D hj with h | h
      · exact Or.inl ⟨hj, h⟩
      · exact Or.inr ⟨hj, h⟩
    · rintro (h | h) <;> exact h.1
  have cU : U.card = if Up D V then 1 else 0 := by
    split_ifs with hu
    · obtain ⟨j, hj, hjq⟩ := exists_straddler_up D hd hVt hu
      rw [Finset.card_eq_one]
      refine ⟨j, ?_⟩
      ext j'
      simp only [hU, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; exact mid_up_unique D h1 hj h2 hjq
      · rintro rfl; exact ⟨hj, hjq⟩
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j hj
      simp only [hU, Finset.mem_filter] at hj
      obtain ⟨Q, hQ, hQ0, hQ1⟩ := hj.2
      exact hu ⟨Q, tile_sub_target D j hQ, hQ0, hQ1⟩
  have cD : Dn.card = if Down D V then 1 else 0 := by
    split_ifs with hu
    · obtain ⟨j, hj, hjq⟩ := exists_straddler_down D hd hVt hu
      rw [Finset.card_eq_one]
      refine ⟨j, ?_⟩
      ext j'
      simp only [hDn, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; exact mid_down_unique D h1 hj h2 hjq
      · rintro rfl; exact ⟨hj, hjq⟩
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j hj
      simp only [hDn, Finset.mem_filter] at hj
      obtain ⟨Q, hQ, hQ0, hQ1⟩ := hj.2
      exact hu ⟨Q, tile_sub_target D j hQ, hQ0, hQ1⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, cU, cD]

theorem atV_card_eq {N : ℕ} (D : Dissection N) (V : Plane) :
    Fintype.card (AtV D V) = (ExtAt D V).card + (MidAt D V).card := by
  unfold AtV
  rw [Fintype.card_subtype, ← Finset.card_union_of_disjoint]
  · congr 1
    ext j
    simp only [ExtAt, MidAt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hj
      have h := carrier_x_mem _ hj
      by_cases h1 : V 0 = xlo (D.tile j)
      · exact Or.inl ⟨hj, Or.inl h1⟩
      · by_cases h2 : V 0 = xhi (D.tile j)
        · exact Or.inl ⟨hj, Or.inr h2⟩
        · exact Or.inr ⟨hj, lt_of_le_of_ne h.1 (Ne.symm h1), lt_of_le_of_ne h.2 h2⟩
    · rintro (h | h) <;> exact h.1
  · rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [ExtAt, MidAt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1.2 with h | h
    · linarith [h2.2.1]
    · linarith [h2.2.2]

end Erdos634.Draft.LaczPathParityC

#print axioms Erdos634.Draft.LaczPathParityC.mid_card
#print axioms Erdos634.Draft.LaczPathParityC.atV_card_eq
