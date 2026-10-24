import Mathlib
import Erdos634.Draft.BeesonZ60A
import Erdos634.Draft.BeesonZ51

/-!
# Beeson-Zhang bridge (3), part B: the edge directions assumed in `BeesonZ51` hold for a real counterclockwise triangle

NOTE, UNAUDITED.  Credit: Beeson-Zhang (arXiv 2604.01314v1, Lemma 5.1, Lemma 4.1), Laczkovich (DCG 48 (2012)), Beeson-Rosu, Paliy, Zhang.
Formalization debt, not progress on the /goal outcomes.

`ccwPhi f p0 p1 p2` is the sum over the three counterclockwise edges `p0->p1->p2->p0` of `length * f (direction)`.
`ccw_phi_true`/`ccw_phi_false` show it equals `BeesonZ51.tilePhi` for the two orientations of the tile `(a,b,c)` with angles
`(alpha, beta = pi/3 - alpha, 2 pi/3)`: this DERIVES the direction bookkeeping that `tile_pair_zero` took as the definition of `tilePhi`.
-/

namespace Erdos634.Draft.BeesonZ60

open Erdos634.Geometry Erdos634.Draft.BeesonZ51

/-- `Phi` of the counterclockwise triangle `p0 p1 p2`. -/
noncomputable def ccwPhi (f : Real.Angle → ℝ) (p0 p1 p2 : Plane) : ℝ :=
  ‖p1 - p0‖ * f (dirA (p1 - p0)) + ‖p2 - p1‖ * f (dirA (p2 - p1)) + ‖p0 - p2‖ * f (dirA (p0 - p2))

/-- the directions of the three ccw edges of a left-turning triangle. -/
theorem ccw_dirs (p0 p1 p2 : Plane) (h01 : p1 - p0 ≠ 0) (h12 : p2 - p1 ≠ 0) (h20 : p0 - p2 ≠ 0)
    (hc : 0 < crs (p1 - p0) (p2 - p1)) :
    dirA (p2 - p1) = dirA (p1 - p0) + ((Real.pi - EuclideanGeometry.angle p0 p1 p2 : ℝ) : Real.Angle) ∧
    dirA (p0 - p2) = dirA (p1 - p0) + ((Real.pi + EuclideanGeometry.angle p1 p0 p2 : ℝ) : Real.Angle) := by
  have hc2 : 0 < crs (p2 - p1) (p0 - p2) := by
    simp only [crs, PiLp.sub_apply] at hc ⊢; nlinarith
  have t1 := turn_rule p0 p1 p2 h01 h12 hc
  have t2 := turn_rule p1 p2 p0 h12 h20 hc2
  have hs := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (p₁ := p0) (p₂ := p1) p2
    (by intro h; apply h01; rw [h]; simp)
  refine ⟨t1, ?_⟩
  rw [t2, t1, add_assoc, ← Real.Angle.coe_add]
  have e1 : EuclideanGeometry.angle p1 p2 p0 = EuclideanGeometry.angle p0 p2 p1 := EuclideanGeometry.angle_comm _ _ _
  have : (Real.pi - EuclideanGeometry.angle p0 p1 p2) + (Real.pi - EuclideanGeometry.angle p1 p2 p0)
      = Real.pi + EuclideanGeometry.angle p1 p0 p2 := by
    have e2 : EuclideanGeometry.angle p2 p0 p1 = EuclideanGeometry.angle p1 p0 p2 := EuclideanGeometry.angle_comm _ _ _
    linarith
  rw [this]

/-- ccw triangle with angles `(alpha, pi/3 - alpha, 2 pi/3)` at `(p0,p1,p2)`: `c, a, b` edges, for any function `f` of the direction. -/
theorem ccw_phi_true_gen (f : Real.Angle → ℝ) (α a b c : ℝ) (p0 p1 p2 : Plane) (h01 : p1 - p0 ≠ 0) (h12 : p2 - p1 ≠ 0)
    (h20 : p0 - p2 ≠ 0) (hc : 0 < crs (p1 - p0) (p2 - p1))
    (hA0 : EuclideanGeometry.angle p1 p0 p2 = α) (hA1 : EuclideanGeometry.angle p0 p1 p2 = Real.pi / 3 - α)
    (hc' : ‖p1 - p0‖ = c) (ha : ‖p2 - p1‖ = a) (hb : ‖p0 - p2‖ = b) :
    ccwPhi f p0 p1 p2 = c * f (dirA (p1 - p0)) + a * f (dirA (p1 - p0) + ((2 * Real.pi / 3 + α : ℝ) : Real.Angle))
      + b * f (dirA (p1 - p0) + ((Real.pi + α : ℝ) : Real.Angle)) := by
  obtain ⟨d1, d2⟩ := ccw_dirs p0 p1 p2 h01 h12 h20 hc
  rw [hA1] at d1
  rw [hA0] at d2
  unfold ccwPhi
  rw [d1, d2, hc', ha, hb]
  have e1 : Real.pi - (Real.pi / 3 - α) = 2 * Real.pi / 3 + α := by ring
  rw [e1]

/-- the mirror orientation: angles `(pi/3 - alpha, alpha, 2 pi/3)` at `(p0,p1,p2)`, edges `c, b, a`. -/
theorem ccw_phi_false_gen (f : Real.Angle → ℝ) (α a b c : ℝ) (p0 p1 p2 : Plane) (h01 : p1 - p0 ≠ 0) (h12 : p2 - p1 ≠ 0)
    (h20 : p0 - p2 ≠ 0) (hc : 0 < crs (p1 - p0) (p2 - p1))
    (hA0 : EuclideanGeometry.angle p1 p0 p2 = Real.pi / 3 - α) (hA1 : EuclideanGeometry.angle p0 p1 p2 = α)
    (hc' : ‖p1 - p0‖ = c) (hb : ‖p2 - p1‖ = b) (ha : ‖p0 - p2‖ = a) :
    ccwPhi f p0 p1 p2 = c * f (dirA (p1 - p0)) + b * f (dirA (p1 - p0) + ((Real.pi - α : ℝ) : Real.Angle))
      + a * f (dirA (p1 - p0) + ((4 * Real.pi / 3 - α : ℝ) : Real.Angle)) := by
  obtain ⟨d1, d2⟩ := ccw_dirs p0 p1 p2 h01 h12 h20 hc
  rw [hA1] at d1
  rw [hA0] at d2
  unfold ccwPhi
  rw [d1, d2, hc', ha, hb]
  have e1 : Real.pi + (Real.pi / 3 - α) = 4 * Real.pi / 3 - α := by ring
  rw [e1]

/-- **Bridge (3), triangle level.** The `ccwPhi` of a real triangle equals `BeesonZ51.tilePhi`. -/
theorem ccw_phi_true (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (a b c : ℝ) (p0 p1 p2 : Plane)
    (h01 : p1 - p0 ≠ 0) (h12 : p2 - p1 ≠ 0) (h20 : p0 - p2 ≠ 0) (hc : 0 < crs (p1 - p0) (p2 - p1))
    (hA0 : EuclideanGeometry.angle p1 p0 p2 = α) (hA1 : EuclideanGeometry.angle p0 p1 p2 = Real.pi / 3 - α)
    (hc' : ‖p1 - p0‖ = c) (ha : ‖p2 - p1‖ = a) (hb : ‖p0 - p2‖ = b) :
    ccwPhi (fAlpha α hα).val p0 p1 p2 = tilePhi α hα a b c true (dirA (p1 - p0)) := by
  rw [ccw_phi_true_gen _ α a b c p0 p1 p2 h01 h12 h20 hc hA0 hA1 hc' ha hb]
  unfold tilePhi; simp only [if_true]; ring

theorem ccw_phi_false (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (a b c : ℝ) (p0 p1 p2 : Plane)
    (h01 : p1 - p0 ≠ 0) (h12 : p2 - p1 ≠ 0) (h20 : p0 - p2 ≠ 0) (hc : 0 < crs (p1 - p0) (p2 - p1))
    (hA0 : EuclideanGeometry.angle p1 p0 p2 = Real.pi / 3 - α) (hA1 : EuclideanGeometry.angle p0 p1 p2 = α)
    (hc' : ‖p1 - p0‖ = c) (hb : ‖p2 - p1‖ = b) (ha : ‖p0 - p2‖ = a) :
    ccwPhi (fAlpha α hα).val p0 p1 p2 = tilePhi α hα a b c false (dirA (p1 - p0)) := by
  rw [ccw_phi_false_gen _ α a b c p0 p1 p2 h01 h12 h20 hc hA0 hA1 hc' hb ha]
  unfold tilePhi; simp only [Bool.false_eq_true, if_false]; ring

#print axioms ccw_phi_true
#print axioms ccw_phi_false

end Erdos634.Draft.BeesonZ60
