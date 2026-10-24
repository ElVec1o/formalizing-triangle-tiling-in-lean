import Mathlib
import Erdos634.Draft.LaczFormal1990G

/-!
# Laczkovich (Combinatorica 10 (1990), Thm 1/2; DCG 48 (2012), Lemma 3.9): direction group, part H (B2)

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990); DCG 48 (2012)), Beeson-Zhang.

Within-tile directions: if a tile `T` is congruent to the model `M`, any two side vectors of `T` are
`DirRel (modelAngles M)` (the exterior angle at a vertex is `pi - A`, `A` a corner angle of `M`).
-/

namespace Erdos634.Laczkovich.L1990H

open Erdos634.Geometry Erdos634.Laczkovich.L1990G

/-- side vector `k` of a tile. -/
def side (T : Tri) (k : Fin 3) : Plane := T.pts (k + 1) - T.pts k

theorem side_ne_zero (T : Tri) (k : Fin 3) : side T k ≠ 0 := by
  unfold side
  rw [sub_ne_zero]
  intro h
  have := T.indep.injective h
  revert this
  fin_cases k <;> decide

/-- The corner angles of the model. -/
def modelAngles (M : Tri) : Set ℝ :=
  {a | ∃ k : Fin 3, a = cornerAngle (M.pts (k + 1)) (M.pts k) (M.pts (k + 2))}

theorem fin3_a : ∀ k : Fin 3, (k + 1) + 2 = k := by decide
theorem fin3_b : ∀ k : Fin 3, (k + 1) + 1 = k + 2 := by decide

theorem tile_side_rel_succ {T M : Tri} (h : T.Congruent M) (k : Fin 3) :
    DirRel (modelAngles M) (side T k) (side T (k + 1)) := by
  have hang : cornerAngle (T.pts k) (T.pts (k + 1)) (T.pts (k + 2))
      = cornerAngle (M.pts (k + 1)) (M.pts k) (M.pts (k + 2)) ∨ True := Or.inr trivial
  clear hang
  -- the angle of T at vertex k+1 is a model angle
  obtain ⟨k', hk'⟩ := congruent_corner_angles h.symm (k + 1)
  rw [fin3_a, fin3_b] at hk'
  have hcomm : cornerAngle (T.pts (k + 2)) (T.pts (k + 1)) (T.pts k)
      = cornerAngle (T.pts k) (T.pts (k + 1)) (T.pts (k + 2)) :=
    EuclideanGeometry.angle_comm (V := Plane) _ _ _
  rw [hcomm] at hk'
  have hmem : cornerAngle (T.pts k) (T.pts (k + 1)) (T.pts (k + 2)) ∈ modelAngles M :=
    ⟨k', hk'⟩
  have ha : T.pts k - T.pts (k + 1) = -(side T k) := by simp [side]
  have hb : T.pts (k + 2) - T.pts (k + 1) = side T (k + 1) := by
    simp only [side, fin3_b]
  have hAng : cornerAngle (T.pts k) (T.pts (k + 1)) (T.pts (k + 2))
      = InnerProductGeometry.angle (-(side T k)) (side T (k + 1)) := by
    rw [← ha, ← hb]
    simp [cornerAngle, EuclideanGeometry.angle, vsub_eq_sub]
  have hne1 : -(side T k) ≠ 0 := neg_ne_zero.mpr (side_ne_zero T k)
  have hne2 : side T (k + 1) ≠ 0 := side_ne_zero T (k + 1)
  rcases rotPar_angle hne1 hne2 with h1 | h1
  · rw [← hAng] at h1
    exact ⟨_, mem_angleGroup hmem, rotPar_neg_left.mp h1⟩
  · rw [← hAng] at h1
    exact ⟨_, (angleGroup _).neg_mem (mem_angleGroup hmem), rotPar_neg_left.mp h1⟩

theorem tile_side_rel {T M : Tri} (h : T.Congruent M) (k l : Fin 3) :
    DirRel (modelAngles M) (side T k) (side T l) := by
  have s1 := fun j => tile_side_rel_succ h j
  have hl : l = k ∨ l = k + 1 ∨ l = k + 2 := by
    revert k l; decide
  rcases hl with rfl | rfl | rfl
  · exact dirRel_refl _ _
  · exact s1 k
  · have e : k + 2 = (k + 1) + 1 := (fin3_b k).symm
    rw [e]
    exact dirRel_trans (side_ne_zero T (k + 1)) (s1 k) (s1 (k + 1))

end Erdos634.Laczkovich.L1990H
