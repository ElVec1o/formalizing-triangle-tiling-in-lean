import Mathlib
import Erdos634.Draft.LaczFormal1990Z

/-!
# DCG 48 (2012), Lemma 3.9: the labelling-free statement

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 3.9), Beeson-Zhang.
`lem39_no_rectangle`: for any `CongruentRegionDissection` of a rectangle `pgramSet O u w` (`u ⟂ w`, nonzero), whatever the
vertex order of the model, the model's angles are not `{pi/8, pi/4, 5pi/8}`, `{pi/4, pi/3, 5pi/12}`, `{pi/12, pi/4, 2pi/3}`
as a multiset (stated as: no permutation `σ` of the vertices sends them to the three listed angles in order).
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.TilePlacement Erdos634.RegionDissection Erdos634.Laczkovich.L1990Z
  Erdos634.Draft.LaczFormal.Thm21

namespace Erdos634.Laczkovich.L1990Z3

theorem angleAt_relabel (T : Tri) (τ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    angleAt (T.relabel τ) k = angleAt T (τ k) := by
  have key : ∀ (τ : Equiv.Perm (Fin 3)) (k : Fin 3),
      (τ (k + 1) = τ k + 1 ∧ τ (k + 2) = τ k + 2) ∨ (τ (k + 1) = τ k + 2 ∧ τ (k + 2) = τ k + 1) := by decide
  unfold angleAt cornerAngle
  simp only [Tri.relabel_pts]
  rcases key τ k with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]; exact EuclideanGeometry.angle_comm _ _ _

/-- relabelled congruent region dissection (same tiles, region; model reindexed). -/
noncomputable def relabelC {N : ℕ} (C : CongruentRegionDissection N) (τ : Equiv.Perm (Fin 3)) :
    CongruentRegionDissection N :=
  { C with model := C.model.relabel τ, tiles_congruent := fun i => (C.tiles_congruent i).relabel τ }

theorem relabelC_region {N : ℕ} (C : CongruentRegionDissection N) (τ : Equiv.Perm (Fin 3)) :
    (relabelC C τ).region = C.region := rfl

/-- **DCG48 Lemma 3.9, labelling-free.**  No congruent dissection of a rectangle `pgramSet O u w` (any `N`, tiles congruent
by isometries incl. reflections, any vertex order of the model) has the three model angles equal, in some order, to one of
the triples `(pi/8, pi/4, 5pi/8)`, `(pi/4, pi/3, 5pi/12)`, `(pi/12, pi/4, 2pi/3)`. -/
theorem lem39_no_rectangle {N : ℕ} (C : CongruentRegionDissection N) (O u w : Plane) (hu : u ≠ 0) (hw : w ≠ 0)
    (hperp : u 0 * w 0 + u 1 * w 1 = 0) (hreg : C.region = pgramSet O u w) (σ : Equiv.Perm (Fin 3)) :
    ¬ ((angleAt C.model (σ 0) = Real.pi / 8 ∧ angleAt C.model (σ 1) = Real.pi / 4 ∧
          angleAt C.model (σ 2) = 5 * Real.pi / 8) ∨
       (angleAt C.model (σ 0) = Real.pi / 4 ∧ angleAt C.model (σ 1) = Real.pi / 3 ∧
          angleAt C.model (σ 2) = 5 * Real.pi / 12) ∨
       (angleAt C.model (σ 0) = Real.pi / 12 ∧ angleAt C.model (σ 1) = Real.pi / 4 ∧
          angleAt C.model (σ 2) = 2 * Real.pi / 3)) := by
  intro h
  have r : ∀ k, angleAt (relabelC C σ).model k = angleAt C.model (σ k) := fun k => angleAt_relabel _ _ _
  have hreg' : (relabelC C σ).region = pgramSet O u w := hreg
  rcases h with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact lem39_no_rectangle_1 (relabelC C σ) O u w hu hw hperp hreg' (by rw [r]; exact a) (by rw [r]; exact b)
      (by rw [r]; exact c)
  · exact lem39_no_rectangle_2 (relabelC C σ) O u w hu hw hperp hreg' (by rw [r]; exact a) (by rw [r]; exact b)
      (by rw [r]; exact c)
  · exact lem39_no_rectangle_3 (relabelC C σ) O u w hu hw hperp hreg' (by rw [r]; exact a) (by rw [r]; exact b)
      (by rw [r]; exact c)

end Erdos634.Laczkovich.L1990Z3

#print axioms Erdos634.Laczkovich.L1990Z3.lem39_no_rectangle
#print axioms Erdos634.Laczkovich.L1990Z.lem39_no_rectangle_1
#print axioms Erdos634.Laczkovich.L1990Z.lem39_no_rectangle_2
#print axioms Erdos634.Laczkovich.L1990Z.lem39_no_rectangle_3
