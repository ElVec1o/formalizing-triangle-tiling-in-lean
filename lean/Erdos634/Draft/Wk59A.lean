import Erdos634.Draft.Wk58S2
import Erdos634.MirrorGauge

/-!
# Wk59A: the reversed mirror polygon `mirrorRev P` (for the clockwise reading of DCG 48 (2012), Thm 2.1 (v))

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, Thm 2.1 (v)); `mirrorPt`, `cornerAngle` machinery of the repo (`MirrorGauge`).

`mirrorRev P` has vertices `v'_i = mirror (v_{-i})` (reflect in the first axis, reverse the order): again strictly convex and counterclockwise.
`side' i = P.side (-i-1)`, `angle' i = P.angle (-i)`, `carrier' = mirror '' carrier`.
-/

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.MirrorGauge

namespace Erdos634.Draft.Wk59

theorem mirrorPt_sub' (u w : Plane) : mirrorPt u - mirrorPt w = mirrorPt (u - w) := by
  ext i; fin_cases i <;> simp [mirrorPt] <;> ring

theorem norm_mirrorPt' (u : Plane) : ‖mirrorPt u‖ = ‖u‖ := by
  have := mirrorPt_dist u 0
  have h0 : mirrorPt (0 : Plane) = 0 := by ext i; fin_cases i <;> simp [mirrorPt]
  rw [h0, dist_eq_norm, dist_eq_norm, sub_zero, sub_zero] at this
  exact this

noncomputable def mirrorLI' : Plane →ₗᵢ[ℝ] Plane where
  toLinearMap := mirrorL
  norm_map' := fun x => norm_mirrorPt' x

theorem cornerAngle_mirror' (A B C : Plane) :
    cornerAngle (mirrorPt A) (mirrorPt B) (mirrorPt C) = cornerAngle A B C := by
  unfold cornerAngle EuclideanGeometry.angle
  simp only [vsub_eq_sub]
  rw [mirrorPt_sub', mirrorPt_sub']
  exact mirrorLI'.angle_map (A - B) (C - B)

theorem cornerAngle_comm' (A B C : Plane) : cornerAngle A B C = cornerAngle C B A := by
  unfold cornerAngle
  exact EuclideanGeometry.angle_comm _ _ _

/-- the key identity: mirroring reverses the sense of the triangle `a, b, y` and swaps the roles of `a` and `b`. -/
theorem cross_mir (a b y : Plane) :
    cross2 (mirrorPt a - mirrorPt b) (mirrorPt y - mirrorPt b) = cross2 (b - a) (y - a) := by
  simp only [cross2, PiLp.sub_apply, mirrorPt_zero, mirrorPt_one]; ring

variable {M : ℕ} [NeZero M]

noncomputable def mirrorRev (P : ConvPoly M) : ConvPoly M where
  v := fun i => mirrorPt (P.v (-i))
  three_le := P.three_le
  left := by
    intro i j hj1 hj2
    have h1 : -j ≠ -i - 1 := by
      intro h; apply hj2
      have : -j = -(i + 1) := by rw [h]; abel
      exact neg_inj.mp this
    have h2 : -j ≠ -i - 1 + 1 := by
      intro h; apply hj1
      have : -j = -i := by rw [h]; abel
      exact neg_inj.mp this
    have := P.left (-i - 1) (-j) h1 h2
    have e1 : -(i + 1) = -i - 1 := by abel
    have e2 : -i - 1 + 1 = -i := by abel
    rw [e2] at this
    show 0 < cross2 (mirrorPt (P.v (-(i + 1))) - mirrorPt (P.v (-i))) (mirrorPt (P.v (-j)) - mirrorPt (P.v (-i)))
    rw [e1, cross_mir]
    exact this

theorem mirrorRev_v (P : ConvPoly M) (i : Fin M) : (mirrorRev P).v i = mirrorPt (P.v (-i)) := rfl

theorem mirrorRev_side (P : ConvPoly M) (i : Fin M) : (mirrorRev P).side i = P.side (-i - 1) := by
  unfold ConvPoly.side
  rw [mirrorRev_v, mirrorRev_v, mirrorPt_dist, dist_comm]
  have e1 : -(i + 1) = -i - 1 := by abel
  have e2 : -i - 1 + 1 = -i := by abel
  rw [e1, e2]

theorem mirrorRev_angle (P : ConvPoly M) (i : Fin M) : (mirrorRev P).angle i = P.angle (-i) := by
  unfold ConvPoly.angle
  rw [mirrorRev_v, mirrorRev_v, mirrorRev_v, cornerAngle_mirror', cornerAngle_comm']
  have e1 : -(i + 1) = -i - 1 := by abel
  have e2 : -(i - 1) = -i + 1 := by abel
  rw [e1, e2]

theorem mirrorRev_carrier (P : ConvPoly M) : (mirrorRev P).carrier = mirrorPt '' P.carrier := by
  ext x
  constructor
  · intro h
    refine ⟨mirrorPt x, ?_, mirrorPt_involutive x⟩
    intro i0
    have := h (-i0 - 1)
    have e1 : -(-i0 - 1 + 1) = i0 := by abel
    have e2 : -(-i0 - 1) = i0 + 1 := by abel
    simp only [ConvPoly.carrier, Set.mem_setOf_eq] at *
    rw [mirrorRev_v, mirrorRev_v, e1, e2] at this
    have hx : x = mirrorPt (mirrorPt x) := (mirrorPt_involutive x).symm
    rw [hx, cross_mir] at this
    exact this
  · rintro ⟨y, hy, rfl⟩
    intro i
    have := hy (-i - 1)
    have e2 : -i - 1 + 1 = -i := by abel
    have e1 : -(i + 1) = -i - 1 := by abel
    rw [e2] at this
    rw [mirrorRev_v, mirrorRev_v, e1, cross_mir]
    exact this

end Erdos634.Draft.Wk59

#print axioms Erdos634.Draft.Wk59.mirrorRev_carrier
#print axioms Erdos634.Draft.Wk59.mirrorRev_angle
#print axioms Erdos634.Draft.Wk59.mirrorRev_side
