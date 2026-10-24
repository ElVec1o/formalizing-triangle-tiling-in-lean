import Erdos634.Draft.BeesonFan5L8PR
import Erdos634.RouteOneThroughEdge
import Erdos634.PinPlumbing

/-!
# Beeson (1206.2229 v4) Lemma 8, fact (E): the point `R` lies in no northwest tile's open edge

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 8, fact (E) and Cases 1a, 1b, 2), Beeson-Rosu, Zhang,
Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

Printed (E): the hypothesis of (D) ("no tile edge along `PR` contains `R` in its interior") holds as soon as `R` lies on a side of
`ABC`, or some other tile has a `gamma` angle at `R`, or some tile contains `R` in the interior of an edge.  Printed reason: an edge
through `R` along `PR` contributes a straight angle `pi` at `R`, Tile 1 contributes `gamma`, and the angle total at `R` is at most
`pi` (side) or `2 pi` (interior).

Here, with `gamma` the local angle of Tile 1 at `R` (`0 < gamma < pi`; for `gamma > pi/2` this is the printed situation), and `j` any
tile with `R` in the open edge `(pts m, pts (m+1))`, `l8_R_not_in_edge` shows `False` in each of the three locations of `R`:
 * `R` a vertex of `ABC` with the target angle below `gamma` (printed hypothesis (iii)),
 * `R` a non-vertex boundary point (angle total `pi`: `pi + gamma > pi`),
 * `R` interior, and Tile 4 (`i4`, `j != i4`) has `R` in the interior of one of its edges (Cases 1b, 2): `pi + pi + gamma > 2 pi`,
   by `RouteOne.shared_edge_interior_excludes_third`.
NOT included: the derivation of `j != i4` from the non-parallel position of the two edges (hypothesis `hj4` below), the
location data (that `R` is where the case tree says), and Case 1c (which does not end in the pigeonhole).
-/

open Erdos634.Geometry MeasureTheory Set

namespace Erdos634.BeesonL8E

variable {N : ℕ}

/-- One tile's angle at a point is at most the target's. -/
theorem tile_angle_le_target (D : Dissection N) (i : Fin N) (p : Plane) :
    (D.tile i).localAngle p ≤ D.target.localAngle p := by
  rw [← D.sum_localAngle_eq p]
  exact Finset.single_le_sum (f := fun k => (D.tile k).localAngle p)
    (fun k _ => (D.tile k).localAngle_nonneg p) (Finset.mem_univ i)

/-- Two distinct tiles' angles at a point add up to at most the target's. -/
theorem two_tiles_angle_le_target (D : Dissection N) {i j : Fin N} (hij : i ≠ j) (p : Plane) :
    (D.tile i).localAngle p + (D.tile j).localAngle p ≤ D.target.localAngle p := by
  rw [← D.sum_localAngle_eq p]
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => (D.tile k).localAngle p)
    (Finset.subset_univ {i, j}) (fun k _ _ => (D.tile k).localAngle_nonneg p)
  rw [Finset.sum_pair hij] at h
  exact h

theorem fin3_shift : ∀ m : Fin 3, m + 2 + 1 = m ∧ m + 2 + 2 = m + 1 := by decide

/-- A point in the open edge `(pts m, pts (m+1))` carries the straight angle `pi`. -/
theorem angle_pi_of_open_edge (T : Tri) (m : Fin 3) {W : Plane}
    (hW : W ∈ openSegment ℝ (T.pts m) (T.pts (m + 1))) : T.localAngle W = Real.pi := by
  have := Erdos634.RouteOne.openSegment_localAngle_pi T (m + 2) (W := W)
  rw [(fin3_shift m).1, (fin3_shift m).2] at this
  exact this hW

/-- **Printed fact (E), all three locations of `R`.**  See the module header. -/
theorem l8_R_not_in_edge (D : Dissection N) (i₁ : Fin N) (R : Plane)
    (hR1 : R ∈ (D.tile i₁).carrier) (hγ0 : 0 < (D.tile i₁).localAngle R)
    (hγπ : (D.tile i₁).localAngle R < Real.pi)
    (hloc : (R ∈ Set.range D.target.pts ∧ D.target.localAngle R < (D.tile i₁).localAngle R) ∨
      (R ∈ frontier D.target.carrier ∧ R ∉ Set.range D.target.pts) ∨
      (R ∈ interior D.target.carrier ∧ ∃ (i₄ : Fin N) (m₄ : Fin 3),
        R ∈ openSegment ℝ ((D.tile i₄).pts m₄) ((D.tile i₄).pts (m₄ + 1))))
    (j : Fin N) (m : Fin 3)
    (hj : R ∈ openSegment ℝ ((D.tile j).pts m) ((D.tile j).pts (m + 1)))
    (hj4 : ∀ (i₄ : Fin N) (m₄ : Fin 3),
      R ∈ openSegment ℝ ((D.tile i₄).pts m₄) ((D.tile i₄).pts (m₄ + 1)) → j ≠ i₄) : False := by
  have hjπ := angle_pi_of_open_edge (D.tile j) m hj
  have hj1 : i₁ ≠ j := by
    intro h; subst h; linarith
  rcases hloc with ⟨-, hlt⟩ | ⟨hfr, hv⟩ | ⟨hint, i₄, m₄, h4⟩
  · exact absurd (tile_angle_le_target D i₁ R) (not_le.mpr hlt)
  · have h2 := two_tiles_angle_le_target D hj1 R
    rw [hjπ, D.target.localAngle_frontier hfr hv] at h2
    linarith
  · have h4π := angle_pi_of_open_edge (D.tile i₄) m₄ h4
    have hj4' := hj4 i₄ m₄ h4
    have h14 : i₁ ≠ i₄ := by
      intro h; subst h; linarith
    have e4 := fin3_shift m₄
    have e1 := fin3_shift m
    refine Erdos634.RouteOne.shared_edge_interior_excludes_third D j i₄ i₁ R hj4' (Ne.symm hj1)
      (Ne.symm h14) hint (m + 2) ?_ (m₄ + 2) ?_ hR1
    · rw [e1.1, e1.2]; exact hj
    · rw [e4.1, e4.2]; exact h4

#print axioms Erdos634.BeesonL8E.l8_R_not_in_edge

end Erdos634.BeesonL8E
