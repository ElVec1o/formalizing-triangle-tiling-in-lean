import Mathlib
import Erdos634.Dissection

/-!
# Beeson (arXiv 1206.1974 v7), Lemma 11.9 repair: the law of cosines for two points on rays from a corner (internal working notes, an earlier work stream)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Lemma 11.9), Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

`cos_law_ray`: `R` on the ray from `A` through `B` and `X` on the ray from `A` through `C`: `|RX|^2 = |RA|^2 + |XA|^2 - 2 |RA| |XA| cos (angle B A C)`.
This is the geometric input of the repaired Lemma 11.9 (see `BeesonRF22A`): `A` the `alpha` corner of the triangle, `R` on the leg, `X` a vertex on the base.
-/

open Erdos634.Geometry

namespace Erdos634.Draft.BeesonRF22B

theorem cos_law_ray {A B C R X : Plane} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hR : R - A = r • (B - A)) (hX : X - A = s • (C - A)) :
    dist R X ^ 2 = dist R A ^ 2 + dist X A ^ 2 - 2 * dist R A * dist X A * Real.cos (cornerAngle B A C) := by
  have h := EuclideanGeometry.law_cos R A X
  have hang : EuclideanGeometry.angle (V := Plane) R A X = cornerAngle B A C := by
    unfold cornerAngle EuclideanGeometry.angle
    simp only [vsub_eq_sub]
    rw [hR, hX, InnerProductGeometry.angle_smul_left_of_pos _ _ hr, InnerProductGeometry.angle_smul_right_of_pos _ _ hs]
  rw [hang] at h
  nlinarith [h]

end Erdos634.Draft.BeesonRF22B

#print axioms Erdos634.Draft.BeesonRF22B.cos_law_ray
