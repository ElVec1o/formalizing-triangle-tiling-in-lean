import Mathlib
import Erdos634.Draft.L1990Thm1D
import Erdos634.Draft.L1990Thm1C
import Erdos634.Draft.TJCHand

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 1 -- witness 2: a dissection into NON-congruent triangles

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 1), Beeson-Zhang.  Formalization debt, not progress
on the /goal outcomes.  (Audit GAP-4 of `internal working notes`.)

`Erdos634.Draft.TJCHand.D : Dissection 3` cuts the triangle `T = (0,0),(4,0),(0,4)` into
`P = (0,0),(2,0),(1,2)`, `Q = (0,0),(1,2),(0,4)`, `R = (2,0),(4,0),(0,4)`.  The tiles are pairwise NON-congruent (areas
`2, 2, 4`: `|det| = 4, 4, 8`, so `R` is not congruent to `P` or `Q`).  We instantiate
`laczkovich1990_thm1_general` on it and conclude the field statement concretely:

* `wit2_general`: the printed conclusion (direction cosets and coordinates in `thm1FieldGen D`);
* `wit2_field_eq_bot`: `thm1FieldGen D = ⊥` (all target coordinates and all tile-angle cotangents are rational);
* `wit2_vertices_rational`: hence every tile vertex has both coordinates rational;
* `wit2_not_congruent_area`: `|det| = 4, 4, 8`, so `R` is not congruent to `P` or `Q`.
-/

namespace Erdos634.Laczkovich.L1990Wit2

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.TJCHand
open Erdos634.Laczkovich.L1990T1D Erdos634.Laczkovich.L1990T1C
open Erdos634.Laczkovich.L1990A (DirOK lcot)

theorem wit2_general :
    (∀ (m : Fin 3) (j : Fin 3) (l : Fin 3),
        Erdos634.Laczkovich.L1990G.DirRel (allAngles D.toRegion) (Erdos634.Laczkovich.L1990H.side D.target m)
          (Erdos634.Laczkovich.L1990H.side (D.tile j) l)) ∧
    (∀ (i : Fin 3) (k : Fin 3), (D.tile i).pts k 0 ∈ thm1FieldGen D ∧ (D.tile i).pts k 1 ∈ thm1FieldGen D) :=
  laczkovich1990_thm1_general D

theorem coords_bot_P : ∀ k v, P.pts k v ∈ (⊥ : Subfield ℝ) := by
  intro k v; fin_cases k <;> fin_cases v <;> simp [P, mkTri, mkPt_zero, mkPt_one]

theorem coords_bot_Q : ∀ k v, Q.pts k v ∈ (⊥ : Subfield ℝ) := by
  intro k v; fin_cases k <;> fin_cases v <;> simp [Q, mkTri, mkPt_zero, mkPt_one]

theorem coords_bot_R : ∀ k v, R.pts k v ∈ (⊥ : Subfield ℝ) := by
  intro k v; fin_cases k <;> fin_cases v <;> simp [R, mkTri, mkPt_zero, mkPt_one]

theorem coords_bot_T : ∀ k v, T.pts k v ∈ (⊥ : Subfield ℝ) := by
  intro k v; fin_cases k <;> fin_cases v <;> simp [T, mkTri, mkPt_zero, mkPt_one]

theorem coords_bot_tile (i : Fin 3) : ∀ k v, (D.tile i).pts k v ∈ (⊥ : Subfield ℝ) := by
  rw [D_tile]
  fin_cases i
  · exact coords_bot_P
  · exact coords_bot_Q
  · exact coords_bot_R

/-- The field of Theorem 1 for this dissection is the field of rationals: every tile-angle cotangent is rational. -/
theorem wit2_field_eq_bot : thm1FieldGen D = ⊥ := by
  apply le_antisymm
  · unfold thm1FieldGen
    rw [Subfield.closure_le]
    rintro x (⟨m, rfl | rfl⟩ | ⟨a, ha, rfl⟩)
    · rw [D_target]; exact coords_bot_T _ _
    · rw [D_target]; exact coords_bot_T _ _
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
      have hd := modelAngles_dirOK_of_coords (⊥ : Subfield ℝ) _ (coords_bot_tile i) a hi
      rcases hd with h | h
      · simp [lcot, h]
      · exact h
  · exact bot_le

/-- **Concrete conclusion**: every tile vertex of the non-congruent dissection has both coordinates rational. -/
theorem wit2_vertices_rational (i : Fin 3) (k : Fin 3) :
    (D.tile i).pts k 0 ∈ (⊥ : Subfield ℝ) ∧ (D.tile i).pts k 1 ∈ (⊥ : Subfield ℝ) := by
  have h := (wit2_general).2 i k
  rwa [wit2_field_eq_bot] at h

/-- The tiles are not all congruent: `|det| = 4, 4, 8` (twice the areas); congruent triangles have equal `|det|`. -/
theorem wit2_det_values :
    |Erdos634.AreaDet.detTri P| = 4 ∧ |Erdos634.AreaDet.detTri Q| = 4 ∧ |Erdos634.AreaDet.detTri R| = 8 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [P, Q, R, detTri_mkTri] <;> norm_num [det3, abs_of_nonneg, abs_of_nonpos]

end Erdos634.Laczkovich.L1990Wit2

#print axioms Erdos634.Laczkovich.L1990Wit2.wit2_general
#print axioms Erdos634.Laczkovich.L1990Wit2.wit2_field_eq_bot
#print axioms Erdos634.Laczkovich.L1990Wit2.wit2_vertices_rational
#print axioms Erdos634.Laczkovich.L1990Wit2.wit2_det_values
