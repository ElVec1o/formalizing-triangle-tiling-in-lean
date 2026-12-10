import Mathlib
import Erdos634.Draft.Wk22Z42Real

/-!
# Wk22Turn: the exterior turn between consecutive left-hand edge directions of a tile (2026-11-22)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.
Credit: Beeson-Zhang (arXiv 2604.01314v1, Section 4.2 and Lemma 5.1: "each tile is oriented counterclockwise ... angles of the four segments"), Zhang, Laczkovich (the invariant `Phi`).
Row: Z-L5.1 (map v46: PARTIAL "gluing step done"; blocker "ccw edge directions of tiles of a tiling").

For a tile `T` the left-hand direction `T.leftDir k` is the edge `k` directed so that `T` lies on its left (counterclockwise orientation, `Dissection.lean`).  The printed Lemma 5.1 computes
the directions of the sides of a kite or parallelogram from the angles of the tile: each next side is the previous one turned by `pi - (interior angle)`.  This is exactly:
* `turn_leftDir`: for every tile `T` and `k`: either `leftDir (k+1)` is a positive multiple of `leftDir k` rotated by `pi - T.angleAt (k+1)` (counterclockwise tile) or the reverse
  (`leftDir k` from `leftDir (k+1)`; this is the clockwise-stored tile, whose left-hand traversal runs backwards).  `DirRot` is `Wk22Z42Real.DirRot`.
* `turn_core`: the algebra (no tile): `dot x y = - |x||y| cos A`, `0 < sin A` give a directed rotation by `pi - A` in one of the two directions.
No witness is needed for `turn_leftDir` (it is a statement about every `Tri`); `turn_leftDir_witness` instantiates it on the unit right triangle.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.Laczkovich.L1990G Erdos634.Draft.Wk22Z42Real

namespace Erdos634.Draft.Wk22Turn

theorem inner_plane (u v : Plane) : inner ℝ u v = dot u v := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, dot]
  ring

theorem norm_sq_plane (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_plane]
  simp [dot]
  ring

theorem lagrange (u v : Plane) : dot u v ^ 2 + cross u v ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
  rw [mul_pow, norm_sq_plane, norm_sq_plane]
  unfold dot cross
  ring

theorem cross_swap (u v : Plane) : cross v u = - cross u v := by
  unfold cross; ring

theorem dot_swap (u v : Plane) : dot v u = dot u v := by
  unfold dot; ring

/-- the algebra of the turn: `dot x y = -|x||y| cos A` and `sin A > 0` give a directed rotation by `pi - A`, from `x` to `y` or from `y` to `x`. -/
theorem turn_core (x y : Plane) (A : ℝ) (hn : 0 < ‖x‖ * ‖y‖) (hsin : 0 < Real.sin A)
    (hd : dot x y = -(‖x‖ * ‖y‖) * Real.cos A) :
    DirRot (Real.pi - A) x y ∨ DirRot (Real.pi - A) y x := by
  have hl := lagrange x y
  have hc2 := Real.sin_sq_add_cos_sq A
  obtain ⟨n, hn_def⟩ : ∃ n, n = ‖x‖ * ‖y‖ := ⟨_, rfl⟩
  rw [← hn_def] at hn hd hl
  have hcr2 : cross x y ^ 2 = (n * Real.sin A) ^ 2 := by
    rw [hd] at hl
    linear_combination hl - n ^ 2 * hc2 + 0
  rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hcr2 with hc | hc
  · left
    have key : Real.cos (Real.pi - A) * dot x y + Real.sin (Real.pi - A) * cross x y = n := by
      rw [Real.cos_pi_sub, Real.sin_pi_sub, hd, hc]
      linear_combination n * hc2
    refine ⟨?_, by rw [key]; exact hn⟩
    show Real.cos (Real.pi - A) * cross x y = Real.sin (Real.pi - A) * dot x y
    rw [Real.cos_pi_sub, Real.sin_pi_sub, hd, hc]
    ring
  · right
    have hc' : cross y x = n * Real.sin A := by rw [cross_swap, hc]; ring
    have hd' : dot y x = -n * Real.cos A := by rw [dot_swap, hd]
    have key : Real.cos (Real.pi - A) * dot y x + Real.sin (Real.pi - A) * cross y x = n := by
      rw [Real.cos_pi_sub, Real.sin_pi_sub, hd', hc']
      linear_combination n * hc2
    refine ⟨?_, by rw [key]; exact hn⟩
    show Real.cos (Real.pi - A) * cross y x = Real.sin (Real.pi - A) * dot y x
    rw [Real.cos_pi_sub, Real.sin_pi_sub, hd', hc']
    ring

theorem fin3_succ2 : ∀ k : Fin 3, k + 1 + 1 = k + 2 := by decide
theorem fin3_succ3 : ∀ k : Fin 3, k + 1 + 2 = k := by decide

/-- the corner angle of a tile at `k+1` against the consecutive sides `s_k`, `s_{k+1}`. -/
theorem dot_sides (T : Tri) (k : Fin 3) :
    dot (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts (k + 1)) =
      -(‖T.pts (k + 1) - T.pts k‖ * ‖T.pts (k + 2) - T.pts (k + 1)‖) * Real.cos (T.angleAt (k + 1)) := by
  have hA : T.angleAt (k + 1) = InnerProductGeometry.angle (T.pts (k + 2) - T.pts (k + 1)) (T.pts k - T.pts (k + 1)) := by
    unfold Tri.angleAt cornerAngle EuclideanGeometry.angle
    rw [fin3_succ2, fin3_succ3]
    rfl
  have hc := InnerProductGeometry.cos_angle_mul_norm_mul_norm (T.pts (k + 2) - T.pts (k + 1)) (T.pts k - T.pts (k + 1))
  rw [inner_plane] at hc
  have h2 : ‖T.pts k - T.pts (k + 1)‖ = ‖T.pts (k + 1) - T.pts k‖ := norm_sub_rev _ _
  rw [h2] at hc
  rw [hA]
  have h1 : dot (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts (k + 1)) =
      - dot (T.pts (k + 2) - T.pts (k + 1)) (T.pts k - T.pts (k + 1)) := by
    unfold dot; simp; ring
  rw [h1, ← hc]
  ring

theorem angle_pos_lt (T : Tri) (j : Fin 3) : 0 < T.angleAt j ∧ T.angleAt j < Real.pi := by
  have p0 : 0 < T.angleAt 0 := Erdos634.MarchFlank.cornerAngle_pos T 0
  have p1 : 0 < T.angleAt 1 := Erdos634.MarchFlank.cornerAngle_pos T 1
  have p2 : 0 < T.angleAt 2 := Erdos634.MarchFlank.cornerAngle_pos T 2
  have hs := Erdos634.Draft.LaczFormal.angleAt_sum T
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
  rcases hj with rfl | rfl | rfl
  · exact ⟨p0, by linarith⟩
  · exact ⟨p1, by linarith⟩
  · exact ⟨p2, by linarith⟩

theorem sin_angle_pos (T : Tri) (j : Fin 3) : 0 < Real.sin (T.angleAt j) := by
  obtain ⟨h0, h1⟩ := angle_pos_lt T j
  exact Real.sin_pos_of_pos_of_lt_pi h0 h1

/-- **The exterior turn of the left-hand edge directions of a tile.** -/
theorem turn_leftDir (T : Tri) (k : Fin 3) :
    DirRot (Real.pi - T.angleAt (k + 1)) (T.leftDir k) (T.leftDir (k + 1)) ∨
    DirRot (Real.pi - T.angleAt (k + 1)) (T.leftDir (k + 1)) (T.leftDir k) := by
  have hu : T.leftDir k ≠ 0 := T.leftDir_ne_zero k
  have hv : T.leftDir (k + 1) ≠ 0 := T.leftDir_ne_zero (k + 1)
  have hnorm : 0 < ‖T.leftDir k‖ * ‖T.leftDir (k + 1)‖ := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
  have hd : dot (T.leftDir k) (T.leftDir (k + 1)) =
      -(‖T.leftDir k‖ * ‖T.leftDir (k + 1)‖) * Real.cos (T.angleAt (k + 1)) := by
    have hk2 : k + 1 + 1 = k + 2 := fin3_succ2 k
    have h := dot_sides T k
    unfold Tri.leftDir
    rw [hk2]
    split_ifs
    · exact h
    · have e : dot (T.pts k - T.pts (k + 1)) (T.pts (k + 1) - T.pts (k + 2)) =
          dot (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts (k + 1)) := by
        unfold dot; simp; ring
      rw [e, norm_sub_rev (T.pts k) (T.pts (k + 1)), norm_sub_rev (T.pts (k + 1)) (T.pts (k + 2))]
      exact h
  exact turn_core _ _ _ hnorm (sin_angle_pos T (k + 1)) hd

/-- the hypotheses are satisfiable (the statement is about every tile); instance: the unit right triangle. -/
theorem turn_leftDir_witness : ∃ T : Tri, ∀ k : Fin 3,
    DirRot (Real.pi - T.angleAt (k + 1)) (T.leftDir k) (T.leftDir (k + 1)) ∨
    DirRot (Real.pi - T.angleAt (k + 1)) (T.leftDir (k + 1)) (T.leftDir k) :=
  ⟨Erdos634.Laczkovich.L1990E.unitTri, fun k => turn_leftDir _ k⟩

end Erdos634.Draft.Wk22Turn

#print axioms Erdos634.Draft.Wk22Turn.turn_core
#print axioms Erdos634.Draft.Wk22Turn.dot_sides
#print axioms Erdos634.Draft.Wk22Turn.turn_leftDir
#print axioms Erdos634.Draft.Wk22Turn.turn_leftDir_witness
