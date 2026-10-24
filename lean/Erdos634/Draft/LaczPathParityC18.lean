import Erdos634.Draft.LaczPathParityC17

/-!
# Path parity (K), chunk C18: assembly.  `SweepCorrection`  =>  `DualBipartite` (NOTE, UNAUDITED)
Credit: Beeson (Lemma 12), Laczkovich, Beeson-Zhang.  Formalization debt, not progress on /goal.
Hypotheses: (i) every tile has pairwise distinct vertex abscissas; (ii) a function `f : R -> Z/2` such that for every tile `i`
the corrected rank `rkT i t + f t` has constant parity along the generic part of the range of `i` (this is (S) with the
bottom-boundary correction; NOT proved here).  Everything else ((A), the cocycle, uniqueness of the tile of a point) is proved.
-/

open scoped Classical

namespace Erdos634.Draft.LaczPathParityC

open Erdos634.Geometry Erdos634.Draft.LaczPathParityB

/-- (S) with a correction term. -/
def SweepCorrection {N : ℕ} (D : Dissection N) (f : ℝ → ZMod 2) : Prop :=
  ∀ i : Fin N, ∀ t t' : ℝ, t ∈ Set.Ioo (xlo (D.tile i)) (xhi (D.tile i)) → t' ∈ Set.Ioo (xlo (D.tile i)) (xhi (D.tile i)) →
    GenericX D t → GenericX D t' → (rkT D i t : ZMod 2) + f t = (rkT D i t' : ZMod 2) + f t'

theorem generic_interior_pt {N : ℕ} (D : Dissection N) (i : Fin N) :
    ∃ x ∈ interior (D.tile i).carrier, GenericX D (x 0) := by
  set B : Finset ℝ := Finset.univ.image (fun m : Fin N => xlo (D.tile m)) ∪ Finset.univ.image (fun m : Fin N => xhi (D.tile m)) with hB
  obtain ⟨t, ht, htB⟩ := ((Set.Ioo_infinite (xlo_lt_xhi (D.tile i))).diff B.finite_toSet).nonempty
  obtain ⟨x, hx, hx0⟩ := interior_at_abscissa (D.tile i) ht
  refine ⟨x, hx, ?_⟩
  rw [hx0]
  intro m
  constructor
  · intro e; apply htB; rw [hB, Finset.mem_coe, Finset.mem_union]; left; exact Finset.mem_image.2 ⟨m, Finset.mem_univ _, e.symm⟩
  · intro e; apply htB; rw [hB, Finset.mem_coe, Finset.mem_union]; right; exact Finset.mem_image.2 ⟨m, Finset.mem_univ _, e.symm⟩

theorem dualBipartite_of_sweep {N : ℕ} (D : Dissection N) (hd : ∀ i, DistinctX (D.tile i)) (f : ℝ → ZMod 2)
    (hS : SweepCorrection D f) : DualBipartite D := by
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
  let G : Fin N → Set Plane := fun i => {x | x ∈ interior (D.tile i).carrier ∧ GenericX D (x 0)}
  have hdd : ∀ y : ZMod 2, y + y = 0 := fun y => CharTwo.add_self_eq_zero y
  have hcr : CrossingParity D G (fun x y => ψ x + ψ y) :=
    { nonempty := fun i => by
        obtain ⟨x, hx, hg⟩ := generic_interior_pt D i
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
        obtain ⟨t, hg, hti, htj, hne⟩ := dualAdj_rank_diff D hd hij
        obtain ⟨x, hx, hx0⟩ := interior_at_abscissa (D.tile i) hti
        obtain ⟨y, hy, hy0⟩ := interior_at_abscissa (D.tile j) htj
        refine ⟨x, ⟨hx, by rw [hx0]; exact hg⟩, y, ⟨hy, by rw [hy0]; exact hg⟩, ?_⟩
        simp only [ψ, hidx i x hx, hidx j y hy, hx0, hy0]
        generalize (rkT D i t : ZMod 2) = a at hne ⊢
        generalize (rkT D j t : ZMod 2) = b at hne ⊢
        generalize f t = c
        revert a b c; decide }
  exact dualBipartite_of_crossingParity D G _ hcr

end Erdos634.Draft.LaczPathParityC

#print axioms Erdos634.Draft.LaczPathParityC.dualBipartite_of_sweep
