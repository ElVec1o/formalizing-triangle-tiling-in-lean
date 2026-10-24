import Erdos634.Draft.LaczPathParityC27

/-!
# Path parity (K), chunk C28: `SweepCorrection` (NOTE, UNAUDITED).  Credit: Beeson (Lemma 12), Laczkovich, Beeson-Zhang.
The corrected rank `rkT i t + fval t` has constant parity along the range of `i`, away from tile-endpoint and vertex abscissas.
Hypotheses: distinct vertex abscissas per tile, and evenness of the tile count at interior tiling vertices.
-/

open scoped Classical
open Filter Topology Set

namespace Erdos634.Draft.LaczPathParityC

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph

def GenericX' {N : ℕ} (D : Dissection N) (t : ℝ) : Prop := GenericX D t ∧ ∀ V ∈ cornerPts D, t ≠ V 0

theorem endpoint_cast_eq {N : ℕ} (D : Dissection N) (hd : ∀ i, DistinctX (D.tile i))
    (hEven : ∀ V ∈ cornerPts D, V ∈ interior D.target.carrier → Even (Fintype.card (AtV D V)))
    (i : Fin N) {e : ℝ} (he : e ∈ Set.Ioo (xlo (D.tile i)) (xhi (D.tile i))) :
    (((Finset.univ.filter (fun j => Below (D.tile j) (D.tile i) ∧ (xlo (D.tile j) = e ∨ xhi (D.tile j) = e))).card : ℕ) : ZMod 2) =
      ∑ V ∈ (BV D).filter (fun V => V 0 = e), cost D V := by
  rw [card_endpoint_eq_sum D hd i e]
  push_cast
  have : ∀ V ∈ (cornerPts D).filter (fun V => V 0 = e),
      (((Finset.filter (fun j => Below (D.tile j) (D.tile i)) (ExtAt D V)).card : ℕ) : ZMod 2) = if V ∈ BV D then cost D V else 0 := by
    intro V hV
    rw [Finset.mem_filter] at hV
    exact vertex_term D hd hEven i hV.1 (by rw [hV.2]; exact he)
  rw [Finset.sum_congr rfl this, ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext V
  simp only [Finset.mem_filter, BV]
  tauto

theorem sweep_const {N : ℕ} (D : Dissection N) (hd : ∀ i, DistinctX (D.tile i))
    (hEven : ∀ V ∈ cornerPts D, V ∈ interior D.target.carrier → Even (Fintype.card (AtV D V)))
    (i : Fin N) {t t' : ℝ} (ht : t ∈ Set.Ioo (xlo (D.tile i)) (xhi (D.tile i)))
    (ht' : t' ∈ Set.Ioo (xlo (D.tile i)) (xhi (D.tile i))) (g : GenericX' D t) (g' : GenericX' D t') :
    (rkT D i t : ZMod 2) + fval D t = (rkT D i t' : ZMod 2) + fval D t' := by
  set E : Finset ℝ := Finset.univ.image (fun m : Fin N => xlo (D.tile m)) ∪ Finset.univ.image (fun m : Fin N => xhi (D.tile m)) ∪
    (cornerPts D).image (fun V => V 0) with hE
  have hmem : ∀ s, s ∈ E ↔ (∃ m, s = xlo (D.tile m)) ∨ (∃ m, s = xhi (D.tile m)) ∨ (∃ V ∈ cornerPts D, s = V 0) := by
    intro s
    simp only [hE, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ((⟨m, rfl⟩ | ⟨m, rfl⟩) | ⟨V, hV, rfl⟩)
      · exact Or.inl ⟨m, rfl⟩
      · exact Or.inr (Or.inl ⟨m, rfl⟩)
      · exact Or.inr (Or.inr ⟨V, hV, rfl⟩)
    · rintro (⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨V, hV, rfl⟩)
      · exact Or.inl (Or.inl ⟨m, rfl⟩)
      · exact Or.inl (Or.inr ⟨m, rfl⟩)
      · exact Or.inr ⟨V, hV, rfl⟩
  have hnotE : ∀ s, GenericX' D s → s ∉ E := by
    intro s gs hs
    rcases (hmem s).1 hs with ⟨m, h⟩ | ⟨m, h⟩ | ⟨V, hV, h⟩
    · exact (gs.1 m).1 h
    · exact (gs.1 m).2 h
    · exact gs.2 V hV h
  refine parity_const_of_events (f := fun s => (rkT D i s : ZMod 2) + fval D s) (a := xlo (D.tile i)) (b := xhi (D.tile i))
    E ?_ ?_ ht ht' (hnotE t g) (hnotE t' g')
  · intro s _ hs
    have g1 : ∀ m, s ≠ xlo (D.tile m) ∧ s ≠ xhi (D.tile m) := fun m =>
      ⟨fun h => hs ((hmem s).2 (Or.inl ⟨m, h⟩)), fun h => hs ((hmem s).2 (Or.inr (Or.inl ⟨m, h⟩)))⟩
    have g2 : ∀ V ∈ cornerPts D, s ≠ V 0 := fun V hV h => hs ((hmem s).2 (Or.inr (Or.inr ⟨V, hV, h⟩)))
    filter_upwards [rk_local (fun j => xlo (D.tile j)) (fun j => xhi (D.tile j)) (fun j i => Below (D.tile j) (D.tile i)) i s g1,
      fval_local D s g2] with u h1 h2
    show (rkT D i u : ZMod 2) + fval D u = (rkT D i s : ZMod 2) + fval D s
    rw [h2]
    exact congrArg (· + fval D s) h1
  · intro e _ heI
    obtain ⟨δ1, hδ1, h1⟩ := rk_jump (fun j => xlo (D.tile j)) (fun j => xhi (D.tile j)) (fun j => xlo_lt_xhi _)
      (fun j i => Below (D.tile j) (D.tile i)) i e
    obtain ⟨δ2, hδ2, h2⟩ := fval_jump D e
    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun s s' a b c d => ?_⟩
    have m1 := min_le_left δ1 δ2
    have m2 := min_le_right δ1 δ2
    have r := h1 s s' (by linarith) b c (by linarith)
    have f := h2 s s' (by linarith) b c (by linarith)
    have ec := endpoint_cast_eq D hd hEven i heI
    show (rkT D i s : ZMod 2) + fval D s = (rkT D i s' : ZMod 2) + fval D s'
    have r' : (rkT D i s' : ZMod 2) = (rkT D i s : ZMod 2) +
        (((Finset.univ.filter (fun j => Below (D.tile j) (D.tile i) ∧ (xlo (D.tile j) = e ∨ xhi (D.tile j) = e))).card : ℕ) : ZMod 2) := r
    rw [r', f, ec]
    have h2 : ∀ y : ZMod 2, y + y = 0 := fun y => CharTwo.add_self_eq_zero y
    calc (rkT D i s : ZMod 2) + fval D s = (rkT D i s : ZMod 2) + fval D s + (∑ V ∈ (BV D).filter (fun V => V 0 = e), cost D V +
          ∑ V ∈ (BV D).filter (fun V => V 0 = e), cost D V) := by rw [h2, add_zero]
      _ = _ := by ring

end Erdos634.Draft.LaczPathParityC

#print axioms Erdos634.Draft.LaczPathParityC.sweep_const
