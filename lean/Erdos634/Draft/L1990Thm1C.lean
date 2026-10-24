import Mathlib
import Erdos634.Draft.L1990Thm1B
import Erdos634.Subdivision
import Erdos634.CellCoord
import Erdos634.Draft.LaczFormal1990E

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 1 -- part C: cotangent of a corner angle, rational specialisation, witnesses

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 1 and its Dehn-type corollary for isosceles
right triangles, p.281); Beeson-Zhang.  Formalization debt, not progress on the /goal outcomes.

* `lcot_cornerAngle`: `cot` of the corner angle at `q` of `p q r` equals `dot(p-q, r-q) / |cross(p-q, r-q)|`.
* `modelAngles_dirOK_of_coords`: a model with vertex coordinates in `F` has `DirOK F` on all its corner angles.
* `thm1_rational_ladder`: witness for every hypothesis of Theorem 1 on a real dissection (scale-2 ladder of the unit right
  triangle, four tiles): all tile vertices are rational (Laczkovich's Dehn-type corollary).
-/

namespace Erdos634.Laczkovich.L1990T1C

open Erdos634.Geometry Erdos634.Laczkovich.L1990G Erdos634.Laczkovich.L1990H Erdos634.Laczkovich.L1990L
open Erdos634.Laczkovich.L1990A (DirOK lcot)

theorem inner_plane (x y : Plane) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem norm_sq_plane (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_plane]; ring

/-- cot of the angle between vectors. -/
theorem lcot_angle (x y : Plane) (hx : x ≠ 0) (hy : y ≠ 0) (hc : cross x y ≠ 0) :
    lcot (InnerProductGeometry.angle x y) = dot x y / |cross x y| := by
  have hN : 0 < ‖x‖ * ‖y‖ := mul_pos (norm_pos_iff.2 hx) (norm_pos_iff.2 hy)
  have hcos : Real.cos (InnerProductGeometry.angle x y) * (‖x‖ * ‖y‖) = dot x y := by
    rw [InnerProductGeometry.cos_angle_mul_norm_mul_norm, inner_plane]; rfl
  have hsin : Real.sin (InnerProductGeometry.angle x y) * (‖x‖ * ‖y‖) = |cross x y| := by
    rw [InnerProductGeometry.sin_angle_mul_norm_mul_norm, inner_plane, inner_plane, inner_plane]
    rw [← Real.sqrt_sq_eq_abs]
    congr 1
    unfold cross; ring
  have habs : 0 < |cross x y| := abs_pos.2 hc
  have hsinpos : Real.sin (InnerProductGeometry.angle x y) ≠ 0 := by
    intro h; rw [h] at hsin; linarith
  unfold lcot
  rw [div_eq_div_iff hsinpos habs.ne']
  calc Real.cos (InnerProductGeometry.angle x y) * |cross x y|
      = Real.cos (InnerProductGeometry.angle x y) * (Real.sin (InnerProductGeometry.angle x y) * (‖x‖ * ‖y‖)) := by
        rw [hsin]
    _ = Real.sin (InnerProductGeometry.angle x y) * (Real.cos (InnerProductGeometry.angle x y) * (‖x‖ * ‖y‖)) := by ring
    _ = dot x y * Real.sin (InnerProductGeometry.angle x y) := by rw [hcos]; ring

theorem sin_angle_zero_of_cross (x y : Plane) (hx : x ≠ 0) (hy : y ≠ 0) (hc : cross x y = 0) :
    Real.sin (InnerProductGeometry.angle x y) = 0 := by
  have hN : 0 < ‖x‖ * ‖y‖ := mul_pos (norm_pos_iff.2 hx) (norm_pos_iff.2 hy)
  have hsin : Real.sin (InnerProductGeometry.angle x y) * (‖x‖ * ‖y‖) = |cross x y| := by
    rw [InnerProductGeometry.sin_angle_mul_norm_mul_norm, inner_plane, inner_plane, inner_plane]
    rw [← Real.sqrt_sq_eq_abs]
    congr 1
    unfold cross; ring
  rw [hc, abs_zero] at hsin
  rcases mul_eq_zero.mp hsin with h | h
  · exact h
  · exact absurd h hN.ne'

/-- **A model with coordinates in `F` has all corner angles `DirOK F`.** -/
theorem modelAngles_dirOK_of_coords (F : Subfield ℝ) (M : Tri) (hM : ∀ k v, M.pts k v ∈ F) :
    ∀ a ∈ modelAngles M, DirOK F a := by
  rintro a ⟨k, rfl⟩
  have hne : ∀ i j : Fin 3, i ≠ j → M.pts i - M.pts j ≠ 0 := by
    intro i j hij h
    exact hij (M.indep.injective (sub_eq_zero.mp h))
  have h1 : (k + 1 : Fin 3) ≠ k := by revert k; decide
  have h2 : (k + 2 : Fin 3) ≠ k := by revert k; decide
  have ha : cornerAngle (M.pts (k + 1)) (M.pts k) (M.pts (k + 2))
      = InnerProductGeometry.angle (M.pts (k + 1) - M.pts k) (M.pts (k + 2) - M.pts k) := rfl
  rw [ha]
  set x := M.pts (k + 1) - M.pts k with hx
  set y := M.pts (k + 2) - M.pts k with hy
  by_cases hc : cross x y = 0
  · exact Or.inl (sin_angle_zero_of_cross x y (hne _ _ h1) (hne _ _ h2) hc)
  · right
    rw [lcot_angle x y (hne _ _ h1) (hne _ _ h2) hc]
    have hxc : ∀ v, x v ∈ F := fun v => by
      simp only [hx, PiLp.sub_apply]; exact F.sub_mem (hM _ _) (hM _ _)
    have hyc : ∀ v, y v ∈ F := fun v => by
      simp only [hy, PiLp.sub_apply]; exact F.sub_mem (hM _ _) (hM _ _)
    have hd : dot x y ∈ F := by unfold dot; exact F.add_mem (F.mul_mem (hxc 0) (hyc 0)) (F.mul_mem (hxc 1) (hyc 1))
    have hcr : cross x y ∈ F := by unfold cross; exact F.sub_mem (F.mul_mem (hxc 0) (hyc 1)) (F.mul_mem (hxc 1) (hyc 0))
    refine F.div_mem hd ?_
    rcases abs_choice (cross x y) with h | h
    · rw [h]; exact hcr
    · rw [h]; exact F.neg_mem hcr

/-! ## Witness: the scale-`k` ladder of a triangle is a real `CongruentDissection` -/

theorem tri_eta' (T : Tri) (h : AffineIndependent ℝ ![T.pts 0, T.pts 1, T.pts 2]) :
    (⟨![T.pts 0, T.pts 1, T.pts 2], h⟩ : Tri) = T := by
  cases T with
  | mk p ip => congr 1; funext i; fin_cases i <;> rfl

theorem indep_eta' (T : Tri) : AffineIndependent ℝ ![T.pts 0, T.pts 1, T.pts 2] := by
  have := T.indep
  convert this using 1; funext i; fin_cases i <;> rfl

/-- `kT` cut into `k^2` copies of `T`. -/
noncomputable def ladderCDT (T : Tri) (k : ℕ) (hk : 0 < k) : CongruentDissection (k * k) where
  toDissection := Erdos634.Subdivision.ladderDissection (T.pts 0) (T.pts 1) (T.pts 2) (indep_eta' T) k hk
  model := T
  tiles_congruent := fun n => by
    have := Erdos634.Subdivision.ladderDissection_congruent (T.pts 0) (T.pts 1) (T.pts 2)
      (indep_eta' T) k hk n
    rw [tri_eta' T (indep_eta' T)] at this
    exact this.symm

theorem ladderCDT_target_mem (F : Subfield ℝ) (T : Tri) (hT : ∀ k v, T.pts k v ∈ F) (k : ℕ) (hk : 0 < k) (m : Fin 3)
    (v : Fin 2) : (ladderCDT T k hk).target.pts m v ∈ F := by
  have hP : ∀ i j : ℕ, Erdos634.Subdivision.P (T.pts 0) (T.pts 1) (T.pts 2) i j v ∈ F := by
    intro i j
    simp only [Erdos634.Subdivision.P, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    exact F.add_mem (F.add_mem (hT _ _) (F.mul_mem (natCast_mem F i) (F.sub_mem (hT _ _) (hT _ _))))
      (F.mul_mem (natCast_mem F j) (F.sub_mem (hT _ _) (hT _ _)))
  show (Erdos634.Subdivision.bigTri (T.pts 0) (T.pts 1) (T.pts 2) (indep_eta' T) k hk).pts m v ∈ F
  fin_cases m
  · exact hT _ _
  · exact hP _ _
  · exact hP _ _

/-- **Dehn-type corollary, on a real dissection.**  The scale-`k` ladder of a triangle with coordinates in `F` has all tile
vertices with coordinates in `F` (hypotheses of Theorem 1 all discharged: `DirOK` from the coordinates, target in `F`). -/
theorem thm1_ladder (F : Subfield ℝ) (T : Tri) (hT : ∀ k v, T.pts k v ∈ F) (k : ℕ) (hk : 0 < k)
    (i : Fin (k * k)) (a : Fin 3) :
    ((ladderCDT T k hk).tile i).pts a 0 ∈ F ∧ ((ladderCDT T k hk).tile i).pts a 1 ∈ F := by
  refine L1990T1B.thm1_free (ladderCDT T k hk) F (modelAngles_dirOK_of_coords F T hT) ?_ i a
  intro m
  exact ⟨ladderCDT_target_mem F T hT k hk m 0, ladderCDT_target_mem F T hT k hk m 1⟩

/-- **Witness**: the four-tile ladder of the unit right triangle; every tile vertex is rational. -/
theorem thm1_unit_ladder_rational (i : Fin (2 * 2)) (a : Fin 3) :
    ((ladderCDT Erdos634.Laczkovich.L1990E.unitTri 2 (by norm_num)).tile i).pts a 0 ∈ (⊥ : Subfield ℝ) ∧
    ((ladderCDT Erdos634.Laczkovich.L1990E.unitTri 2 (by norm_num)).tile i).pts a 1 ∈ (⊥ : Subfield ℝ) :=
  thm1_ladder ⊥ _ (fun k v => Erdos634.Laczkovich.L1990E.pts_mem_bot k v) 2 (by norm_num) i a

/-- **Witness for the bundled statement**: `laczkovich1990_thm1` applies to a real four-tile dissection. -/
theorem thm1_bundled_witness :
    (∀ (m : Fin 3) (j : Fin (2 * 2)) (l : Fin 3),
        DirRel (modelAngles (ladderCDT Erdos634.Laczkovich.L1990E.unitTri 2 (by norm_num)).model)
          (side (ladderCDT Erdos634.Laczkovich.L1990E.unitTri 2 (by norm_num)).target m)
          (side ((ladderCDT Erdos634.Laczkovich.L1990E.unitTri 2 (by norm_num)).tile j) l)) ∧
    (∀ (i : Fin (2 * 2)) (a : Fin 3),
        ((ladderCDT Erdos634.Laczkovich.L1990E.unitTri 2 (by norm_num)).tile i).pts a 0 ∈
          L1990T1B.thm1Field (ladderCDT Erdos634.Laczkovich.L1990E.unitTri 2 (by norm_num)) ∧
        ((ladderCDT Erdos634.Laczkovich.L1990E.unitTri 2 (by norm_num)).tile i).pts a 1 ∈
          L1990T1B.thm1Field (ladderCDT Erdos634.Laczkovich.L1990E.unitTri 2 (by norm_num))) :=
  L1990T1B.laczkovich1990_thm1 _

end Erdos634.Laczkovich.L1990T1C

#print axioms Erdos634.Laczkovich.L1990T1A.abscissas_thm1
#print axioms Erdos634.Laczkovich.L1990T1B.laczkovich1990_thm1
#print axioms Erdos634.Laczkovich.L1990T1C.thm1_unit_ladder_rational
#print axioms Erdos634.Laczkovich.L1990T1C.thm1_bundled_witness
#print axioms Erdos634.Laczkovich.L1990T1C.lcot_angle
