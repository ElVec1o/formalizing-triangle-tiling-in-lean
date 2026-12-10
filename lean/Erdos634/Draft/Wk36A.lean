import Erdos634.Draft.LaczFormal9z6
import Erdos634.Draft.Wk35RegStruct

/-!
# Wk36A: bookkeeping for gluing regular congruent dissections (DCG 48 (2012), Theorem 2.1, existence, cases (vi), (v))

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, Sect. 2, existence proofs pp. 334-336, the sentence
"the tiling obtained is regular" for tilings glued from regular pieces); `unionCongruentRegion` is the repo's gluing.

* `remodel`: change the model of a `CongruentRegionDissection` to a congruent triangle (tiles/region unchanged); `regular_remodel` keeps `RegularPQ`
  when the model has the same corner angles vertex by vertex.
* `cntR_union`, `regular_union`: corner counts add under `unionCongruentRegion`; a union of two `RegularPQ` pieces with the same model is `RegularPQ`.
  (Regularity is a pointwise count at EVERY point of the plane, so a piece that is regular everywhere contributes `n_alpha = n_beta` at every point.)
* `interior_union_disj`: for closed `A, B` whose interiors miss the interior of `C`, the interior of `A u B` misses the interior of `C`.
* `carrier_closed`: the carrier of a `ConvPoly` is closed.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement

namespace Erdos634.Draft.Wk36

/-- change the model of a congruent region dissection to a congruent triangle. -/
def remodel {N : ℕ} (C : CongruentRegionDissection N) (M' : Tri) (h : M'.Congruent C.model) : CongruentRegionDissection N where
  toRegionDissection := C.toRegionDissection
  model := M'
  tiles_congruent := fun i => (C.tiles_congruent i).trans h.symm

theorem regular_remodel {N : ℕ} (C : CongruentRegionDissection N) (M' : Tri) (h : M'.Congruent C.model)
    (hang : ∀ j, angleAt M' j = angleAt C.model j) (hC : RegularPQ C) : RegularPQ (remodel C M' h) := by
  obtain ⟨idx, hidx, hreg⟩ := hC
  refine ⟨idx, fun i v => ?_, hreg⟩
  show angleAt M' (idx i v) = angleAt (C.tile i) v
  rw [hang]; exact hidx i v

open Classical in
theorem cntR_eq_sum {N : ℕ} (C : CongruentRegionDissection N) (idx : Fin N → Equiv.Perm (Fin 3)) (X : Plane) (l : Fin 3) :
    cntR C idx X l = ∑ i : Fin N, ∑ v : Fin 3, if ((C.tile i).pts v = X ∧ idx i v = l) then 1 else 0 := by
  unfold cntR
  rw [Finset.card_filter, Fintype.sum_prod_type]

theorem ucr_tile_left {M N : ℕ} (C1 : CongruentRegionDissection M) (C2 : CongruentRegionDissection N)
    (hm : C1.model = C2.model) (hd : Disjoint (interior C1.region) (interior C2.region)) (j : Fin M) :
    (unionCongruentRegion C1 C2 hm hd).tile (Fin.castAdd N j) = C1.tile j := Fin.append_left _ _ j

theorem ucr_tile_right {M N : ℕ} (C1 : CongruentRegionDissection M) (C2 : CongruentRegionDissection N)
    (hm : C1.model = C2.model) (hd : Disjoint (interior C1.region) (interior C2.region)) (j : Fin N) :
    (unionCongruentRegion C1 C2 hm hd).tile (Fin.natAdd M j) = C2.tile j := Fin.append_right _ _ j

theorem cntR_union {M N : ℕ} (C1 : CongruentRegionDissection M) (C2 : CongruentRegionDissection N)
    (hm : C1.model = C2.model) (hd : Disjoint (interior C1.region) (interior C2.region))
    (i1 : Fin M → Equiv.Perm (Fin 3)) (i2 : Fin N → Equiv.Perm (Fin 3)) (X : Plane) (l : Fin 3) :
    cntR (unionCongruentRegion C1 C2 hm hd) (Fin.append i1 i2) X l = cntR C1 i1 X l + cntR C2 i2 X l := by
  rw [cntR_eq_sum, cntR_eq_sum, cntR_eq_sum, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, ucr_tile_left, ucr_tile_right]

theorem regular_union {M N : ℕ} (C1 : CongruentRegionDissection M) (C2 : CongruentRegionDissection N)
    (hm : C1.model = C2.model) (hd : Disjoint (interior C1.region) (interior C2.region))
    (h1 : RegularPQ C1) (h2 : RegularPQ C2) : RegularPQ (unionCongruentRegion C1 C2 hm hd) := by
  obtain ⟨i1, a1, r1⟩ := h1
  obtain ⟨i2, a2, r2⟩ := h2
  refine ⟨Fin.append i1 i2, ?_, ?_⟩
  · intro i v
    induction i using Fin.addCases with
    | left j =>
      rw [ucr_tile_left, Fin.append_left]
      exact a1 j v
    | right j =>
      rw [ucr_tile_right, Fin.append_right]
      have := a2 j v
      rw [← hm] at this
      exact this
  · intro X
    rw [cntR_union, cntR_union, r1 X, r2 X]

theorem interior_union_disj {A B C : Set Plane} (hA : IsClosed A) (hB : IsClosed B)
    (hAC : Disjoint (interior A) (interior C)) (hBC : Disjoint (interior B) (interior C)) :
    Disjoint (interior (A ∪ B)) (interior C) := by
  rw [Set.disjoint_left]
  intro z hz hzC
  have hW : IsOpen (interior (A ∪ B) ∩ interior C) := isOpen_interior.inter isOpen_interior
  have hU : ∀ y ∈ interior (A ∪ B) ∩ interior C, y ∈ B := by
    intro y hy
    by_contra hyB
    have hO : IsOpen (interior (A ∪ B) ∩ interior C ∩ Bᶜ) := hW.inter hB.isOpen_compl
    have hsub : interior (A ∪ B) ∩ interior C ∩ Bᶜ ⊆ A :=
      fun x hx => (interior_subset hx.1.1).resolve_right hx.2
    have := hO.subset_interior_iff.mpr hsub
    exact Set.disjoint_left.mp hAC (this ⟨⟨hy.1, hy.2⟩, hyB⟩) hy.2
  have := hW.subset_interior_iff.mpr (fun y hy => hU y hy)
  exact Set.disjoint_left.mp hBC (this ⟨hz, hzC⟩) hzC

theorem carrier_closed {M : ℕ} [NeZero M] (P : ConvPoly M) : IsClosed P.carrier := by
  unfold ConvPoly.carrier
  have : {x : Plane | ∀ i : Fin M, 0 ≤ cross2 (P.v (i + 1) - P.v i) (x - P.v i)} =
      ⋂ i : Fin M, {x : Plane | 0 ≤ cross2 (P.v (i + 1) - P.v i) (x - P.v i)} := by
    ext x; simp
  rw [this]
  refine isClosed_iInter fun i => isClosed_le continuous_const ?_
  unfold cross2
  fun_prop

end Erdos634.Draft.Wk36

#print axioms Erdos634.Draft.Wk36.regular_union
#print axioms Erdos634.Draft.Wk36.interior_union_disj
#print axioms Erdos634.Draft.Wk36.regular_remodel
#print axioms Erdos634.Draft.Wk36.carrier_closed
