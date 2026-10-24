import Erdos634.Draft.LaczPathParityC26

/-!
# Path parity (K), chunk C27: the endpoint count at an abscissa equals the jump of the correction, mod 2 (NOTE, UNAUDITED)
Credit: Beeson (Lemma 12), Laczkovich, Beeson-Zhang.  Hypothesis `hEven`: interior tiling vertices carry an even number of tiles
(`LaczPathParityC.interiorFansEven`, C1, for Lemma 12's hypotheses).
-/

open scoped Classical

namespace Erdos634.Draft.LaczPathParityC

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczPathParityB

theorem vertex_term {N : ℕ} (D : Dissection N) (hd : ∀ i, DistinctX (D.tile i))
    (hEven : ∀ V ∈ cornerPts D, V ∈ interior D.target.carrier → Even (Fintype.card (AtV D V)))
    (i : Fin N) {V : Plane} (hV : V ∈ cornerPts D) (hi : V 0 ∈ Set.Ioo (xlo (D.tile i)) (xhi (D.tile i))) :
    (((Finset.filter (fun j => Below (D.tile j) (D.tile i)) (ExtAt D V)).card : ℕ) : ZMod 2) =
      if V ∈ BV D then cost D V else 0 := by
  have hVt : V ∈ D.target.carrier := by
    obtain ⟨m, -, hm⟩ := Finset.mem_biUnion.mp hV
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hm
    rw [← hk]; exact tile_sub_target D m (subset_convexHull ℝ _ ⟨k, rfl⟩)
  have het := tile_range_sub_target D i hi
  have hcnt := count_below_ext D V i hi
  have hmid := mid_card D hd hV
  have hat := atV_card_eq D V
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  by_cases hU : Up D V <;> by_cases hDn : Down D V
  · -- interior vertex
    have hint := interior_of_up_down D hVt het hU hDn
    have hev := hEven V hV hint
    rw [if_pos hU, if_pos hDn] at hmid
    have : Even (ExtAt D V).card := by
      obtain ⟨r, hr⟩ := hev
      exact ⟨r - 1, by omega⟩
    have hnb : V ∉ BV D := by simp [BV, hDn]
    rw [if_neg hnb, hcnt]
    split_ifs
    · exact (ZMod.natCast_eq_zero_iff_even).2 this
    · simp
  · -- bottom vertex
    have hB : V ∈ BV D := by simp [BV, hV, hU, hDn]
    rw [if_pos hB]
    have hup : ∃ Q ∈ (D.tile i).carrier, Q 0 = V 0 ∧ V 1 < Q 1 := by
      obtain ⟨P, P', hP, hP', hP0, hP'0, hlt⟩ := section_nondeg (D.tile i) hi
      refine ⟨P', hP', hP'0, ?_⟩
      by_contra hc
      exact hDn ⟨P, tile_sub_target D i hP, by rw [hP0], by linarith [not_lt.1 hc]⟩
    rw [hcnt, if_pos hup]
    rw [if_pos hU, if_neg hDn] at hmid
    unfold cost
    have : (Fintype.card (AtV D V) : ZMod 2) = ((ExtAt D V).card : ZMod 2) + 1 := by
      rw [hat, hmid]; push_cast; ring
    rw [this, add_assoc, h2, add_zero]
  · -- top vertex
    have hnb : V ∉ BV D := by simp [BV, hU]
    rw [if_neg hnb, hcnt]
    have : ¬ ∃ Q ∈ (D.tile i).carrier, Q 0 = V 0 ∧ V 1 < Q 1 := by
      rintro ⟨Q, hQ, hQ0, hQ1⟩
      exact hU ⟨Q, tile_sub_target D i hQ, hQ0, hQ1⟩
    rw [if_neg this]; simp
  · exfalso
    rcases up_or_down D het with h | h
    · exact hU h
    · exact hDn h

end Erdos634.Draft.LaczPathParityC

#print axioms Erdos634.Draft.LaczPathParityC.vertex_term
