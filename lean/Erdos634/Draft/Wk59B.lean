import Erdos634.Draft.Wk59A

/-!
# Wk59B: the mirror image of a congruent region dissection, and transport of `RegularPQ`

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (DCG 48 (2012), Thm 2.1 (v)); `Tri.mirror`, `Tri.congruent_self_mirror` (`MirrorGauge`).

`mirrorC C`: region `mirror '' C.region`, tiles `Tri.mirror (C.tile i)`, SAME model (every tile is congruent to its mirror).  `RegularPQ` and the model angles are unchanged.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.MirrorGauge Erdos634.TilePlacement

namespace Erdos634.Draft.Wk59

variable {N : ℕ}

noncomputable def mirrorC (C : CongruentRegionDissection N) : CongruentRegionDissection N where
  region := mirrorPt '' C.region
  tile := fun i => Tri.mirror (C.tile i)
  covers := by
    have : (⋃ i, mirrorPt '' (C.tile i).carrier) = mirrorPt '' (⋃ i, (C.tile i).carrier) := by
      rw [Set.image_iUnion]
    simp only [Tri.carrier_mirror]
    rw [this, C.covers]
  interiors_disjoint := by
    intro i j hij
    have hd : Disjoint (interior (C.tile i).carrier) (interior (C.tile j).carrier) :=
      C.interiors_disjoint hij
    simp only [Tri.carrier_mirror]
    have hi : ∀ k, interior (mirrorPt '' (C.tile k).carrier) = mirrorPt '' interior (C.tile k).carrier := by
      intro k
      have := mirrorHomeo.image_interior (C.tile k).carrier
      simpa using this.symm
    rw [hi, hi]
    exact (Set.disjoint_image_iff mirrorPt_injective).mpr hd
  model := C.model
  tiles_congruent := fun i => (Tri.congruent_self_mirror (C.tile i)).symm.trans (C.tiles_congruent i)

theorem mirrorC_region (C : CongruentRegionDissection N) : (mirrorC C).region = mirrorPt '' C.region := rfl
theorem mirrorC_model (C : CongruentRegionDissection N) : (mirrorC C).model = C.model := rfl
theorem mirrorC_tile (C : CongruentRegionDissection N) (i : Fin N) : (mirrorC C).tile i = Tri.mirror (C.tile i) := rfl

theorem angleAt_mirror (T : Tri) (j : Fin 3) : angleAt (Tri.mirror T) j = angleAt T j := by
  unfold angleAt
  simp only [Tri.mirror_pts, Function.comp]
  exact cornerAngle_mirror' _ _ _

theorem cntR_mirrorC (C : CongruentRegionDissection N) (idx : Fin N → Equiv.Perm (Fin 3)) (X : Plane) (l : Fin 3) :
    cntR (mirrorC C) idx X l = cntR C idx (mirrorPt X) l := by
  unfold cntR
  congr 1
  apply Finset.filter_congr
  intro p _
  show (mirrorPt ((C.tile p.1).pts p.2) = X ∧ idx p.1 p.2 = l) ↔ ((C.tile p.1).pts p.2 = mirrorPt X ∧ idx p.1 p.2 = l)
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by rw [← h1, mirrorPt_involutive], h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, mirrorPt_involutive], h2⟩

theorem regularPQ_mirrorC (C : CongruentRegionDissection N) (h : RegularPQ C) : RegularPQ (mirrorC C) := by
  obtain ⟨idx, hidx, hcnt⟩ := h
  refine ⟨idx, fun i v => ?_, fun X => ?_⟩
  · rw [mirrorC_model, mirrorC_tile, angleAt_mirror]; exact hidx i v
  · rw [cntR_mirrorC, cntR_mirrorC]; exact hcnt _

end Erdos634.Draft.Wk59

#print axioms Erdos634.Draft.Wk59.regularPQ_mirrorC
#print axioms Erdos634.Draft.Wk59.angleAt_mirror
