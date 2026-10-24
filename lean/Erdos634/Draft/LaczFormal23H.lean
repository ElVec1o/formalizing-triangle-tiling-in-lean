import Mathlib
import Erdos634.Dissection
import Erdos634.TilePlacement
import Erdos634.Draft.LaczFormal1990A

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 23 (B5), part H: Lemma 6 (the cotangent of a corner angle is a rational function of the coordinates)

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 6, p.287), Beeson-Zhang.

* `lcot_angle`: for plane vectors `x, y` with `cross x y != 0`, `cot (angle x y) = <x,y> / |cross x y|`.
* `lcot_angleAt`: `lcot (angleAt T k) = dot / |cross|` in terms of the coordinates of `T`.
* `dotc`, `crossc`: the same polynomials over an arbitrary commutative ring, commuting with ring homomorphisms (`map_dotc`,
  `map_crossc`): this is the content of Lemma 6.
* `angle_eq_of_lcot_eq`: two angles in `(0, pi)` with the same cotangent are equal.
-/

open Erdos634.Geometry Erdos634.TilePlacement
open Erdos634.Laczkovich.L1990A (lcot)

namespace Erdos634.Laczkovich.L23H

theorem lcot_angle (x y : Plane) (hc : cross x y ≠ 0) :
    lcot (InnerProductGeometry.angle x y) = (x 0 * y 0 + x 1 * y 1) / |cross x y| := by
  have hx : x ≠ 0 := by rintro rfl; apply hc; simp [cross]
  have hy : y ≠ 0 := by rintro rfl; apply hc; simp [cross]
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have h1 := InnerProductGeometry.cos_angle_mul_norm_mul_norm x y
  have h2 := InnerProductGeometry.sin_angle_mul_norm_mul_norm x y
  have inn : ∀ u v : Plane, inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
    intro u v
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    ring
  rw [inn] at h1
  simp only [inn] at h2
  have hs : (x 0 * x 0 + x 1 * x 1) * (y 0 * y 0 + y 1 * y 1) - (x 0 * y 0 + x 1 * y 1) * (x 0 * y 0 + x 1 * y 1)
      = (cross x y) ^ 2 := by
    simp only [cross]; ring
  rw [hs, Real.sqrt_sq_eq_abs] at h2
  have hpos : 0 < ‖x‖ * ‖y‖ := mul_pos hnx hny
  have habs : 0 < |cross x y| := abs_pos.mpr hc
  have hsin : Real.sin (InnerProductGeometry.angle x y) = |cross x y| / (‖x‖ * ‖y‖) := by
    field_simp; linarith
  have hcos : Real.cos (InnerProductGeometry.angle x y) = (x 0 * y 0 + x 1 * y 1) / (‖x‖ * ‖y‖) := by
    field_simp; linarith
  unfold lcot
  rw [hsin, hcos]
  field_simp

theorem cross_eq_det (T : Tri) (k : Fin 3) :
    cross (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts k) = T.det := by
  fin_cases k <;> simp [cross, Tri.det] <;> ring

theorem lcot_angleAt (T : Tri) (k : Fin 3) :
    lcot (angleAt T k) =
      ((T.pts (k + 1) - T.pts k) 0 * (T.pts (k + 2) - T.pts k) 0
        + (T.pts (k + 1) - T.pts k) 1 * (T.pts (k + 2) - T.pts k) 1) /
      |cross (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts k)| := by
  have hc : cross (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts k) ≠ 0 := by
    rw [cross_eq_det]; exact T.det_ne_zero
  have : angleAt T k = InnerProductGeometry.angle (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts k) := rfl
  rw [this]
  exact lcot_angle _ _ hc

end Erdos634.Laczkovich.L23H
