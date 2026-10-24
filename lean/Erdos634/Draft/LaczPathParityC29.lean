import Erdos634.Draft.LaczPathParityC28

/-!
# Path parity (K), chunk C29: assembly with generic abscissas avoiding the tiling vertices (NOTE, UNAUDITED)
Credit: Beeson (Lemma 12), Laczkovich, Beeson-Zhang.  Primed copies of C17/C18 with `GenericX'`; then
`dualBipartite_of_distinctX`: `DualBipartite D` from distinct vertex abscissas per tile and evenness at interior vertices.
-/

open scoped Classical

namespace Erdos634.Draft.LaczPathParityC

open Erdos634.Geometry Erdos634.Draft.LaczPathParityB Erdos634.Draft.LaczFormal.Graph

theorem dualAdj_rank_diff' {N : ℕ} (D : Dissection N) (hd : ∀ i, DistinctX (D.tile i)) {i j : Fin N}
    (h : DualAdj D i j) :
    ∃ t : ℝ, GenericX' D t ∧ t ∈ Set.Ioo (xlo (D.tile i)) (xhi (D.tile i)) ∧ t ∈ Set.Ioo (xlo (D.tile j)) (xhi (D.tile j)) ∧
      (rkT D i t : ZMod 2) ≠ (rkT D j t : ZMod 2) := by
  obtain ⟨hij, P, Q, hPQ, hseg⟩ := h
  have hP : P ∈ (D.tile i).carrier ∩ (D.tile j).carrier := hseg (left_mem_segment ℝ P Q)
  have hQ : Q ∈ (D.tile i).carrier ∩ (D.tile j).carrier := hseg (right_mem_segment ℝ P Q)
  have hnv := dualAdj_nonvertical D hd hPQ hP hQ hij
  -- wlog P 0 < Q 0
  suffices key : ∀ P Q : Plane, P ≠ Q → segment ℝ P Q ⊆ (D.tile i).carrier ∩ (D.tile j).carrier → P 0 < Q 0 →
      ∃ t : ℝ, GenericX' D t ∧ t ∈ Set.Ioo (xlo (D.tile i)) (xhi (D.tile i)) ∧ t ∈ Set.Ioo (xlo (D.tile j)) (xhi (D.tile j)) ∧
        (rkT D i t : ZMod 2) ≠ (rkT D j t : ZMod 2) by
    rcases lt_or_gt_of_ne hnv with hlt | hgt
    · exact key P Q hPQ hseg hlt
    · exact key Q P hPQ.symm (by rwa [segment_symm]) hgt
  intro P Q hPQ hseg hlt
  have hP : P ∈ (D.tile i).carrier ∩ (D.tile j).carrier := hseg (left_mem_segment ℝ P Q)
  have hQ : Q ∈ (D.tile i).carrier ∩ (D.tile j).carrier := hseg (right_mem_segment ℝ P Q)
  set B : Finset ℝ := (Finset.univ.image (fun m : Fin N => xlo (D.tile m)) ∪ Finset.univ.image (fun m : Fin N => xhi (D.tile m))) ∪
    (cornerPts D).image (fun V => V 0) with hB
  obtain ⟨t, ht, htB⟩ := ((Set.Ioo_infinite hlt).diff B.finite_toSet).nonempty
  have htB' : t ∉ B := fun hh => htB hh
  have hgen : GenericX' D t := by
    refine ⟨fun m => ⟨?_, ?_⟩, fun V hV e => ?_⟩
    · intro e; apply htB'; rw [hB, Finset.mem_union, Finset.mem_union]; left; left; exact Finset.mem_image.2 ⟨m, Finset.mem_univ _, e.symm⟩
    · intro e; apply htB'; rw [hB, Finset.mem_union, Finset.mem_union]; left; right; exact Finset.mem_image.2 ⟨m, Finset.mem_univ _, e.symm⟩
    · apply htB'; rw [hB, Finset.mem_union]; right; exact Finset.mem_image.2 ⟨V, hV, e.symm⟩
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


/-- (S) with a correction term, generic abscissas also avoiding the tiling vertices. -/
def SweepCorrection' {N : ℕ} (D : Dissection N) (f : ℝ → ZMod 2) : Prop :=
  ∀ i : Fin N, ∀ t t' : ℝ, t ∈ Set.Ioo (xlo (D.tile i)) (xhi (D.tile i)) → t' ∈ Set.Ioo (xlo (D.tile i)) (xhi (D.tile i)) →
    GenericX' D t → GenericX' D t' → (rkT D i t : ZMod 2) + f t = (rkT D i t' : ZMod 2) + f t'

theorem generic_interior_pt' {N : ℕ} (D : Dissection N) (i : Fin N) :
    ∃ x ∈ interior (D.tile i).carrier, GenericX' D (x 0) := by
  set B : Finset ℝ := (Finset.univ.image (fun m : Fin N => xlo (D.tile m)) ∪ Finset.univ.image (fun m : Fin N => xhi (D.tile m))) ∪
    (cornerPts D).image (fun V => V 0) with hB
  obtain ⟨t, ht, htB⟩ := ((Set.Ioo_infinite (xlo_lt_xhi (D.tile i))).diff B.finite_toSet).nonempty
  obtain ⟨x, hx, hx0⟩ := interior_at_abscissa (D.tile i) ht
  refine ⟨x, hx, ?_⟩
  rw [hx0]
  refine ⟨fun m => ⟨?_, ?_⟩, fun V hV e => ?_⟩
  · intro e; apply htB; rw [hB, Finset.mem_coe, Finset.mem_union, Finset.mem_union]; left; left; exact Finset.mem_image.2 ⟨m, Finset.mem_univ _, e.symm⟩
  · intro e; apply htB; rw [hB, Finset.mem_coe, Finset.mem_union, Finset.mem_union]; left; right; exact Finset.mem_image.2 ⟨m, Finset.mem_univ _, e.symm⟩
  · apply htB; rw [hB, Finset.mem_coe, Finset.mem_union]; right; exact Finset.mem_image.2 ⟨V, hV, e.symm⟩

theorem dualBipartite_of_sweep' {N : ℕ} (D : Dissection N) (hd : ∀ i, DistinctX (D.tile i)) (f : ℝ → ZMod 2)
    (hS : SweepCorrection' D f) : DualBipartite D := by
  by_cases hN : N = 0
  · subst hN; exact ⟨fun _ => 0, fun i => i.elim0⟩
  let i0 : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
  let idx : Plane → Fin N := fun x => if h : ∃ i, x ∈ interior (D.tile i).carrier then Classical.choose h else i0
  have hidx : ∀ i x, x ∈ interior (D.tile i).carrier → idx x = i := by
    intro i x hx
    have h : ∃ i, x ∈ interior (D.tile i).carrier := ⟨i, hx⟩
    simp only [idx, dif_pos h]
    by_contra hne
    exact Set.disjoint_left.1 (D.interiors_disjoint hne) (Classical.choose_spec h) hx
  let ψ : Plane → ZMod 2 := fun x => (rkT D (idx x) (x 0) : ZMod 2) + f (x 0)
  let G : Fin N → Set Plane := fun i => {x | x ∈ interior (D.tile i).carrier ∧ GenericX' D (x 0)}
  have hdd : ∀ y : ZMod 2, y + y = 0 := fun y => CharTwo.add_self_eq_zero y
  have hcr : CrossingParity D G (fun x y => ψ x + ψ y) :=
    { nonempty := fun i => by
        obtain ⟨x, hx, hg⟩ := generic_interior_pt' D i
        exact ⟨x, hx, hg⟩
      cocycle := fun i j k x _ y _ z _ => by
        have := hdd (ψ y)
        calc ψ x + ψ y + (ψ y + ψ z) = ψ x + (ψ y + ψ y) + ψ z := by ring
          _ = ψ x + ψ z := by rw [this]; ring
      same := fun i x hx y hy => by
        have e : ψ x = ψ y := by
          simp only [ψ, hidx i x hx.1, hidx i y hy.1]
          exact hS i _ _ (interior_x_mem _ hx.1 |> fun h => ⟨h.1, h.2⟩) (interior_x_mem _ hy.1 |> fun h => ⟨h.1, h.2⟩) hx.2 hy.2
        rw [e]; exact hdd _
      across := fun i j hij => by
        obtain ⟨t, hg, hti, htj, hne⟩ := dualAdj_rank_diff' D hd hij
        obtain ⟨x, hx, hx0⟩ := interior_at_abscissa (D.tile i) hti
        obtain ⟨y, hy, hy0⟩ := interior_at_abscissa (D.tile j) htj
        refine ⟨x, ⟨hx, by rw [hx0]; exact hg⟩, y, ⟨hy, by rw [hy0]; exact hg⟩, ?_⟩
        simp only [ψ, hidx i x hx, hidx j y hy, hx0, hy0]
        generalize (rkT D i t : ZMod 2) = a at hne ⊢
        generalize (rkT D j t : ZMod 2) = b at hne ⊢
        generalize f t = c
        revert a b c; decide }
  exact dualBipartite_of_crossingParity D G _ hcr


theorem dualBipartite_of_distinctX {N : ℕ} (D : Dissection N) (hd : ∀ i, DistinctX (D.tile i))
    (hEven : ∀ V ∈ cornerPts D, V ∈ interior D.target.carrier → Even (Fintype.card (AtV D V))) : DualBipartite D :=
  dualBipartite_of_sweep' D hd (fval D) (fun i t t' ht ht' g g' => sweep_const D hd hEven i ht ht' g g')

end Erdos634.Draft.LaczPathParityC

#print axioms Erdos634.Draft.LaczPathParityC.dualBipartite_of_distinctX
