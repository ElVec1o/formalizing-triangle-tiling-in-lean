import Erdos634.Draft.BeesonL77A
import Erdos634.Draft.BeesonL71D

/-!
# Beeson 1206.1974 v7, Lemma 7.2 (i): the wall hypotheses of an internal segment (`wall_hyps_of_internal`)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Def. 6.1 and Lemma 7.2), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

For an `InternalSeg D X Y` (`BeesonL71D`) there is a nonzero linear functional `f` with `X`, `Y` on the line `{f = c0}` such that the hypotheses `hS`, `hint`, `hwall` of
`BeesonSegWalk.interior_segment_walk` hold (only its `hNS` hypothesis, that no chain edge straddles an endpoint, remains).  `hwall` uses that a point of the
frontier of one tile is in no tile interior (`Dissection.carrier_point_not_interior`).
-/

open Erdos634.Geometry Erdos634.Draft.BeesonL71

namespace Erdos634.Draft.BeesonL77

variable {N : ℕ}

theorem wall_hyps_of_internal (D : Dissection N) {X Y : Plane} (h : InternalSeg D X Y) :
    ∃ (f : Plane →ₗ[ℝ] ℝ) (c0 : ℝ), f ≠ 0 ∧ segment ℝ X Y ⊆ {y | f y = c0} ∧
      openSegment ℝ X Y ⊆ interior D.target.carrier ∧
      (∀ y ∈ openSegment ℝ X Y, ∀ i, y ∉ interior (D.tile i).carrier) := by
  obtain ⟨hXY, -, -, hfr, hopen⟩ := h
  have hu : Y - X ≠ 0 := sub_ne_zero.mpr hXY.symm
  refine ⟨crossL (Y - X), cross (Y - X) X, crossL_ne_zero hu, ?_, hopen, ?_⟩
  · intro z hz
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have hY : cross (Y - X) Y = cross (Y - X) X := by
      have h2 : cross (Y - X) Y = cross (Y - X) (X + (Y - X)) := by congr 1; abel
      rw [h2, cross_add_right, cross_self, add_zero]
    show cross (Y - X) (a • X + b • Y) = _
    rw [cross_add_right, cross_smul_right, cross_smul_right, hY, ← add_mul, hab, one_mul]
  · intro y hy i hyi
    obtain ⟨j, hj⟩ := hfr y (openSegment_subset_segment ℝ X Y hy)
    have hjc : y ∈ (D.tile j).carrier := by
      have hcl : IsClosed (D.tile j).carrier := (D.tile j).isCompact.isClosed
      exact hcl.closure_subset_iff.mpr (subset_refl _) (frontier_subset_closure hj)
    by_cases hij : i = j
    · subst hij
      exact hj.2 hyi
    · exact D.carrier_point_not_interior hjc i hij hyi

end Erdos634.Draft.BeesonL77

#print axioms Erdos634.Draft.BeesonL77.wall_hyps_of_internal
