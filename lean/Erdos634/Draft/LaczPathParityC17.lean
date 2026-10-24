import Erdos634.Draft.LaczPathParityC16

/-!
# Path parity (K), chunk C17: (A) for a dual edge (NOTE, UNAUDITED).  Credit: Beeson (Lemma 12), Laczkovich, Beeson-Zhang.
-/

open scoped Classical

namespace Erdos634.Draft.LaczPathParityC

open Erdos634.Geometry Erdos634.Draft.LaczPathParityB

theorem dualAdj_rank_diff {N : ℕ} (D : Dissection N) (hd : ∀ i, DistinctX (D.tile i)) {i j : Fin N}
    (h : DualAdj D i j) :
    ∃ t : ℝ, GenericX D t ∧ t ∈ Set.Ioo (xlo (D.tile i)) (xhi (D.tile i)) ∧ t ∈ Set.Ioo (xlo (D.tile j)) (xhi (D.tile j)) ∧
      (rkT D i t : ZMod 2) ≠ (rkT D j t : ZMod 2) := by
  obtain ⟨hij, P, Q, hPQ, hseg⟩ := h
  have hP : P ∈ (D.tile i).carrier ∩ (D.tile j).carrier := hseg (left_mem_segment ℝ P Q)
  have hQ : Q ∈ (D.tile i).carrier ∩ (D.tile j).carrier := hseg (right_mem_segment ℝ P Q)
  have hnv := dualAdj_nonvertical D hd hPQ hP hQ hij
  -- wlog P 0 < Q 0
  suffices key : ∀ P Q : Plane, P ≠ Q → segment ℝ P Q ⊆ (D.tile i).carrier ∩ (D.tile j).carrier → P 0 < Q 0 →
      ∃ t : ℝ, GenericX D t ∧ t ∈ Set.Ioo (xlo (D.tile i)) (xhi (D.tile i)) ∧ t ∈ Set.Ioo (xlo (D.tile j)) (xhi (D.tile j)) ∧
        (rkT D i t : ZMod 2) ≠ (rkT D j t : ZMod 2) by
    rcases lt_or_gt_of_ne hnv with hlt | hgt
    · exact key P Q hPQ hseg hlt
    · exact key Q P hPQ.symm (by rwa [segment_symm]) hgt
  intro P Q hPQ hseg hlt
  have hP : P ∈ (D.tile i).carrier ∩ (D.tile j).carrier := hseg (left_mem_segment ℝ P Q)
  have hQ : Q ∈ (D.tile i).carrier ∩ (D.tile j).carrier := hseg (right_mem_segment ℝ P Q)
  set B : Finset ℝ := Finset.univ.image (fun m : Fin N => xlo (D.tile m)) ∪ Finset.univ.image (fun m : Fin N => xhi (D.tile m)) with hB
  obtain ⟨t, ht, htB⟩ := ((Set.Ioo_infinite hlt).diff B.finite_toSet).nonempty
  have htB' : t ∉ B := fun hh => htB hh
  have hgen : GenericX D t := by
    intro m
    constructor
    · intro e; apply htB'; rw [hB, Finset.mem_union]; left; exact Finset.mem_image.2 ⟨m, Finset.mem_univ _, e.symm⟩
    · intro e; apply htB'; rw [hB, Finset.mem_union]; right; exact Finset.mem_image.2 ⟨m, Finset.mem_univ _, e.symm⟩
  have hPi := carrier_x_mem _ hP.1; have hPj := carrier_x_mem _ hP.2
  have hQi := carrier_x_mem _ hQ.1; have hQj := carrier_x_mem _ hQ.2
  have hti : t ∈ Set.Ioo (xlo (D.tile i)) (xhi (D.tile i)) := ⟨by linarith [ht.1, hPi.1], by linarith [ht.2, hQi.2]⟩
  have htj : t ∈ Set.Ioo (xlo (D.tile j)) (xhi (D.tile j)) := ⟨by linarith [ht.1, hPj.1], by linarith [ht.2, hQj.2]⟩
  -- the point z of the segment on the line x = t
  set a : ℝ := (Q 0 - t) / (Q 0 - P 0) with ha
  have hden : 0 < Q 0 - P 0 := by linarith
  have ha0 : 0 ≤ a := div_nonneg (by linarith [ht.2]) hden.le
  have ha1 : 0 ≤ 1 - a := by rw [sub_nonneg, ha, div_le_one hden]; linarith [ht.1]
  have hz : a • P + (1 - a) • Q ∈ segment ℝ P Q := ⟨a, 1 - a, ha0, ha1, by ring, rfl⟩
  have hz0 : (a • P + (1 - a) • Q) 0 = t := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha]
    field_simp; ring
  refine ⟨t, hgen, hti, htj, ?_⟩
  have zi := (hseg hz).1; have zj := (hseg hz).2
  rcases below_or_above (D.interiors_disjoint hij) hti htj with hb | hb
  · have := rank_adjacent D hij hti htj zi zj hz0 hb
    rw [this]; push_cast
    intro e; have : (1 : ZMod 2) = 0 := by linear_combination -e
    exact absurd this (by decide)
  · have := rank_adjacent D hij.symm htj hti zj zi hz0 hb
    rw [this]; push_cast
    intro e; have : (1 : ZMod 2) = 0 := by linear_combination e
    exact absurd this (by decide)

end Erdos634.Draft.LaczPathParityC

#print axioms Erdos634.Draft.LaczPathParityC.dualAdj_rank_diff
