import Mathlib
import Erdos634.Draft.L1990Thm1C

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 1 -- part D: arbitrary (non-congruent) triangles, triangle target

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 1: the triangles `A_1, ..., A_N` need not be
similar or congruent), Beeson-Zhang.  Formalization debt, not progress on the /goal outcomes.

Parts A-C assumed all tiles congruent to one model.  Here every tile is an arbitrary triangle: the relevant angle set is
`allAngles R = union of the corner angles of all tiles`.  The direction-coset claim and the coordinate claim are proved for
this set, for any `Dissection N` of a triangle (the convex hypothesis of Lemma 3 is a triangle target).

Scope of THIS file: triangle targets only.  (STATUS updated 2026-10-24: convex polygons are covered in `L1990Thm1F/G`, and
non-convex simple polygons in `L1990NC2*`/`L1990NC3*`, final theorem `L1990NC3.laczkovich1990_thm1_simplePolygon`;
background in `internal working notes`.  A non-congruent witness of the theorem below is in `L1990Thm1Wit2.lean`.)
-/

namespace Erdos634.Laczkovich.L1990T1D

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.DissectionMap Erdos634.Laczkovich.L1990G Erdos634.Laczkovich.L1990H
open Erdos634.Laczkovich.L1990I Erdos634.Laczkovich.L1990J Erdos634.Laczkovich.L1990K Erdos634.Laczkovich.L1990L
open Erdos634.Laczkovich.L1990A (DirOK lcot)
open Erdos634.Laczkovich.L1990F2 Erdos634.Laczkovich.L1990F3 Erdos634.Laczkovich.L1990F5 Erdos634.Laczkovich.L1990F6c

theorem dirRel_mono {S S' : Set ℝ} (h : S ⊆ S') {u v : Plane} : DirRel S u v → DirRel S' u v := by
  rintro ⟨θ, hθ, hr⟩
  exact ⟨θ, AddSubgroup.closure_mono (Set.union_subset_union_left _ h) hθ, hr⟩

/-- The union of the corner angles of all tiles. -/
def allAngles {N : ℕ} (R : RegionDissection N) : Set ℝ := ⋃ i, modelAngles (R.tile i)

theorem tile_rel_all {N : ℕ} (R : RegionDissection N) (i : Fin N) (k l : Fin 3) :
    DirRel (allAngles R) (side (R.tile i) k) (side (R.tile i) l) :=
  dirRel_mono (Set.subset_iUnion (fun i => modelAngles (R.tile i)) i)
    (tile_side_rel (Tri.Congruent.refl (R.tile i)) k l)

theorem adj_dirRel_gen {N : ℕ} (R : RegionDissection N) {v w : Fin N}
    (h : Adj R v w) (k l : Fin 3) :
    DirRel (allAngles R) (side (R.tile v) k) (side (R.tile w) l) := by
  obtain ⟨hvw, x, y, hxy, hseg⟩ := h
  obtain ⟨⟨k', hk'⟩, ⟨l', hl'⟩⟩ :=
    contact_parallel (R.interiors_disjoint hvw) (x := x) (y := y) hseg
  have hn : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hcr : cross (side (R.tile v) k') (side (R.tile w) l') = 0 :=
    Erdos634.Geometry.cross_eq_zero_of_common_ker hn hk' hl'
  have a1 := tile_rel_all R v k k'
  have a2 : DirRel (allAngles R) (side (R.tile v) k') (side (R.tile w) l') := dirRel_of_cross hcr
  have a3 := tile_rel_all R w l' l
  exact dirRel_trans (side_ne_zero _ _) (dirRel_trans (side_ne_zero _ _) a1 a2) a3

/-- Any two tile sides, arbitrary triangles, convex region: `DirRel` modulo all tile angles. -/
theorem sides_dirRel_gen {N : ℕ} (R : RegionDissection N) (hconv : Convex ℝ R.region)
    (i j : Fin N) (k l : Fin 3) :
    DirRel (allAngles R) (side (R.tile i) k) (side (R.tile j) l) := by
  have hreach := reach_all R hconv i j
  induction hreach generalizing k l with
  | refl => exact tile_rel_all R i k l
  | @step v w hr hadj ih =>
    have hadj' : Adj R v w := by
      rcases hadj with h | h
      · exact h
      · exact h.symm'
    exact dirRel_trans (side_ne_zero (R.tile v) 0) (ih k 0) (adj_dirRel_gen R hadj' 0 l)

theorem region_isClosed_gen {N : ℕ} (R : RegionDissection N) : IsClosed R.region := by
  rw [← R.covers]
  exact isClosed_iUnion_of_finite (fun i => (R.tile i).isCompact.isClosed)

theorem boundary_segment_dirRel_gen {N : ℕ} (R : RegionDissection N) (hconv : Convex ℝ R.region)
    {x y : Plane} (hxy : x ≠ y) (hseg : segment ℝ x y ⊆ frontier R.region) (j : Fin N) (l : Fin 3) :
    DirRel (allAngles R) (y - x) (side (R.tile j) l) := by
  obtain ⟨i, k, hik⟩ := exists_side_parallel (ι := Fin N) R.tile (x := x) (y := y) (by
    intro t ht
    have hz := hseg (point_mem_segment x y ht)
    have hzR : x + t • (y - x) ∈ R.region := (region_isClosed_gen R).frontier_subset hz
    have hzR' := hzR
    rw [← R.covers] at hzR'
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hzR'
    refine ⟨i, hi, fun hint => hz.2 (R.tile_interior_subset i hint)⟩)
  have h1 : DirRel (allAngles R) (y - x) (side (R.tile i) k) := dirRel_of_cross hik
  exact dirRel_trans (side_ne_zero (R.tile i) k) h1 (sides_dirRel_gen R hconv i j k l)

/-- direction-coset claim for a triangle target, arbitrary tiles. -/
theorem target_side_dirRel_gen {N : ℕ} (D : Dissection N) (m : Fin 3) (j : Fin N) (l : Fin 3) :
    DirRel (allAngles D.toRegion) (side D.target m) (side (D.tile j) l) :=
  boundary_segment_dirRel_gen D.toRegion D.target.convex (x := D.target.pts m) (y := D.target.pts (m + 1))
    (by
      intro h
      have := D.target.indep.injective h
      revert this; fin_cases m <;> decide)
    (edge_subset_frontier D.target m) j l

/-- **Theorem 1, abscissas, arbitrary triangles.** -/
theorem abscissas_thm1_gen {N : ℕ} (D : Dissection N) (F : Subfield ℝ)
    (hS : ∀ a ∈ allAngles D.toRegion, DirOK F a) (hT : ∀ m, D.target.pts m 0 ∈ F ∧ D.target.pts m 1 ∈ F)
    (i : Fin N) (k : Fin 3) : (D.tile i).pts k 0 ∈ F := by
  have hne := L1990T1A.absc_nonempty D
  have hsl : ∀ j, SlopeIn F (D.toRegion.tile j) := by
    intro j
    refine L1990T1A.slopeIn_of_rel F (s := side D.target 0) (side_ne_zero _ _) ?_ ?_ _ ?_
    · simp only [side, PiLp.sub_apply]; exact F.sub_mem (hT _).1 (hT _).1
    · simp only [side, PiLp.sub_apply]; exact F.sub_mem (hT _).2 (hT _).2
    · intro l
      exact dirRel_cot hS (target_side_dirRel_gen D 0 j l)
  obtain ⟨⟨m1, h1⟩, ⟨m2, h2⟩⟩ := L1990T1A.absc_extremes D hne
  exact abscissas_in_field D.toRegion D.target.convex F hsl hne (by rw [h1]; exact (hT _).1)
    (by rw [h2]; exact (hT _).1) ((D.tile i).pts k 0) (mem_absc D.toRegion i k)

/-! ## Ordinates by the swap, and the bundled theorem -/

theorem modelAngles_congr {T U : Tri} (h : T.Congruent U) : modelAngles U ⊆ modelAngles T := by
  rintro a ⟨j, rfl⟩
  obtain ⟨k, hk⟩ := congruent_corner_angles h j
  exact ⟨k, hk⟩

theorem mapTri_swap_congruent (T : Tri) : (mapTri L1990T1B.swapE T).Congruent T := by
  refine ⟨L1990T1B.swapL.symm.toIsometryEquiv, Equiv.refl _, fun k => ?_⟩
  show L1990T1B.swapL.symm (L1990T1B.swapE (T.pts k)) = T.pts (Equiv.refl _ k)
  rw [L1990T1B.swapE_apply]
  simp

theorem allAngles_swap {N : ℕ} (D : Dissection N) :
    allAngles (mapDissection L1990T1B.swapE D).toRegion ⊆ allAngles D.toRegion := by
  intro a ha
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
  exact Set.mem_iUnion.mpr ⟨i, modelAngles_congr (mapTri_swap_congruent (D.tile i)).symm hi⟩

theorem ordinates_thm1_gen {N : ℕ} (D : Dissection N) (F : Subfield ℝ)
    (hS : ∀ a ∈ allAngles D.toRegion, DirOK F a) (hT : ∀ m, D.target.pts m 0 ∈ F ∧ D.target.pts m 1 ∈ F)
    (i : Fin N) (k : Fin 3) : (D.tile i).pts k 1 ∈ F := by
  have := abscissas_thm1_gen (mapDissection L1990T1B.swapE D) F (fun a ha => hS a (allAngles_swap D ha))
    (by
      intro m
      show (L1990T1B.swapL (D.target.pts m)) 0 ∈ F ∧ (L1990T1B.swapL (D.target.pts m)) 1 ∈ F
      rw [L1990T1B.swapL_zero, L1990T1B.swapL_one]
      exact ⟨(hT m).2, (hT m).1⟩) i k
  have h2 : ((mapDissection L1990T1B.swapE D).tile i).pts k 0 = (D.tile i).pts k 1 := L1990T1B.swapL_zero _
  rwa [h2] at this

/-- The field generated by the coordinates of the three target vertices and the cotangents of the angles of all tiles. -/
noncomputable def thm1FieldGen {N : ℕ} (D : Dissection N) : Subfield ℝ :=
  Subfield.closure ({x | ∃ m : Fin 3, x = D.target.pts m 0 ∨ x = D.target.pts m 1} ∪ lcot '' allAngles D.toRegion)

/-- **Laczkovich, Combinatorica 10 (1990), Theorem 1, for a triangle `P` and arbitrary tiles `A_1, ..., A_N`**, as printed,
with the direction-coset claim of its proof (every side of `P` differs in direction from every tile side by an element of
the group generated by the tile angles and `pi`). -/
theorem laczkovich1990_thm1_general {N : ℕ} (D : Dissection N) :
    (∀ (m : Fin 3) (j : Fin N) (l : Fin 3),
        DirRel (allAngles D.toRegion) (side D.target m) (side (D.tile j) l)) ∧
    (∀ (i : Fin N) (k : Fin 3), (D.tile i).pts k 0 ∈ thm1FieldGen D ∧ (D.tile i).pts k 1 ∈ thm1FieldGen D) := by
  have hS : ∀ a ∈ allAngles D.toRegion, DirOK (thm1FieldGen D) a := fun a ha =>
    Or.inr (Subfield.subset_closure (Or.inr ⟨a, ha, rfl⟩))
  have hT : ∀ m, D.target.pts m 0 ∈ thm1FieldGen D ∧ D.target.pts m 1 ∈ thm1FieldGen D := fun m =>
    ⟨Subfield.subset_closure (Or.inl ⟨m, Or.inl rfl⟩), Subfield.subset_closure (Or.inl ⟨m, Or.inr rfl⟩)⟩
  exact ⟨fun m j l => target_side_dirRel_gen D m j l,
    fun i k => ⟨abscissas_thm1_gen D _ hS hT i k, ordinates_thm1_gen D _ hS hT i k⟩⟩

/-- The congruent case is a special case (consistency with Part B): `allAngles` is contained in the model angles. -/
theorem allAngles_subset_model {N : ℕ} (D : CongruentDissection N) :
    allAngles D.toDissection.toRegion ⊆ modelAngles D.model := by
  intro a ha
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
  exact modelAngles_congr (D.tiles_congruent i).symm hi

/-- **Witness (hypotheses satisfiable)**: the real four-tile ladder of the unit right triangle, viewed as a plain `Dissection`
(its tiles happen to be congruent, so this does not exercise non-congruent tiles; the non-congruent witness is
`L1990Thm1Wit2.lean`, added 2026-10-24).  The direction-coset conjunct of `laczkovich1990_thm1_general` holds on it. -/
theorem general_witness_ladder :
    (∀ (m : Fin 3) (j : Fin (2 * 2)) (l : Fin 3),
      DirRel (allAngles (L1990T1C.ladderCDT Erdos634.Laczkovich.L1990E.unitTri 2 (by norm_num)).toDissection.toRegion)
        (side (L1990T1C.ladderCDT Erdos634.Laczkovich.L1990E.unitTri 2 (by norm_num)).target m)
        (side ((L1990T1C.ladderCDT Erdos634.Laczkovich.L1990E.unitTri 2 (by norm_num)).tile j) l)) :=
  (laczkovich1990_thm1_general (L1990T1C.ladderCDT Erdos634.Laczkovich.L1990E.unitTri 2 (by norm_num)).toDissection).1

end Erdos634.Laczkovich.L1990T1D

#print axioms Erdos634.Laczkovich.L1990T1D.laczkovich1990_thm1_general
#print axioms Erdos634.Laczkovich.L1990T1D.general_witness_ladder
