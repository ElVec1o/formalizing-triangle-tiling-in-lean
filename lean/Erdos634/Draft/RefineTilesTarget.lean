-- Draft/RefineTilesTarget.lean -- NOTE, UNAUDITED (audit-fix pass 2026-10-26, SL13).
-- `RefineTiles.refine_congruent` concludes only `F.model = E.model`; its header says the refined dissection is "of D.target".
-- This NEW file states the target clause: `refine_congruent_target` (F.target = D.target and F.model = E.model).  The proof is the
-- proof of `refine_congruent` repeated with `rfl` for the target (it is definitionally `D.target`, `Compose.compose_target`).
-- Credit: Beeson-Rosu, Bonfioli, Paliy, Herdt.  New leaf file: no existing file is edited, no dependent is rebuilt.
import Erdos634.Draft.RefineTiles

namespace Erdos634.Draft.RefineTilesTarget
open Erdos634.Geometry Erdos634.DissectionMap Erdos634.Draft.RefineTiles

/-- **Refinement with the target recorded**: the refined dissection has the SAME target as `D` and the model of `E`. -/
theorem refine_congruent_target {N M : ℕ} (D : CongruentDissection N) (E : CongruentDissection M)
    (hE : D.model.Congruent E.target) :
    ∃ F : CongruentDissection (N * M), F.target = D.target ∧ F.model = E.model := by
  classical
  have hex : ∀ i : Fin N, ∃ (h : Plane ≃ᵢ Plane) (σ : Equiv.Perm (Fin 3)),
      ∀ k, h ((D.tile i).pts k) = E.target.pts (σ k) := fun i =>
    ((D.tiles_congruent i).trans hE)
  choose h σ hh using hex
  let inner : Fin N → Dissection M := fun i => mapDissection (isoAff (h i).symm) E.toDissection
  have hpts : ∀ i k, isoAff (h i).symm (E.target.pts (σ i k)) = (D.tile i).pts k := by
    intro i k
    rw [isoAff_apply, ← hh i k]; exact (h i).symm_apply_apply _
  have hin : ∀ i, ((inner i).target).carrier = (D.tile i).carrier := by
    intro i
    show (mapTri (isoAff (h i).symm) E.target).carrier = _
    simp only [mapTri, Tri.carrier]
    congr 1
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      obtain ⟨k, rfl⟩ := (σ i).surjective j
      exact ⟨k, (hpts i k).symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨σ i k, hpts i k⟩
  refine ⟨{ toDissection := Erdos634.Compose.compose D.toDissection inner hin
            model := E.model
            tiles_congruent := fun n => ?_ }, rfl, rfl⟩
  rw [Erdos634.Compose.compose_tile]
  refine Tri.Congruent.trans (U := E.tile (finProdFinEquiv.symm n).2) ?_ (E.tiles_congruent _)
  exact ⟨h (finProdFinEquiv.symm n).1, 1, fun k => by simp [inner, mapTri, mapDissection, isoAff_apply]⟩

end Erdos634.Draft.RefineTilesTarget

#print axioms Erdos634.Draft.RefineTilesTarget.refine_congruent_target
