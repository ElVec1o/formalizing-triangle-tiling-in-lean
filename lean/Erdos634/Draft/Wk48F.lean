import Erdos634.Draft.Wk48E

/-!
# Wk48F: the turn at a vertex in terms of the interior angle (DCG 19 Lemma 7, atom ANG-1)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
For the incoming edge vector `a = V - p` and the outgoing `b = q - V` (both nonzero), with `theta = pi - intAngle3 p V q`:
`cos theta = <a, b> / (|a| |b|)` and `sin theta = cross(a, b) / (|a| |b|)` (`turn_cos_sin`).  So the outgoing direction is the incoming direction rotated by
`pi - (interior angle)` (the exterior turn), for left turns and right turns alike.  This is the exact statement used by ANG
(classes of the zig-zag vertices; "the sides `V_{i-1}V_i` and `V_{i+1}V_{i+2}` are parallel"; "all sides in two directions" in the base case).
-/

namespace Erdos634.Draft.Wk48

open scoped Classical RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E

/-- cross product of plane vectors -/
def crs (a b : Plane) : ℝ := a 0 * b 1 - a 1 * b 0

/-- interior angle of the corner `p V q` of a counterclockwise polygon -/
noncomputable def intAngle3 (p V q : Plane) : ℝ :=
  if 0 ≤ oriP p V q then cornerAngle p V q else 2 * Real.pi - cornerAngle p V q

theorem intAngle_eq {n : ℕ} [NeZero n] (v : Fin n → Plane) (j : Fin n) :
    intAngle v j = intAngle3 (v (j - 1)) (v j) (v (j + 1)) := rfl

theorem oriP_eq_crs (p V q : Plane) : oriP p V q = crs (V - p) (q - V) := by
  simp [oriP, crs]; ring

theorem inner_eq (a b : Plane) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

theorem norm_sq_eq (a : Plane) : ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]; ring

theorem lagrange (a b : Plane) : crs a b ^ 2 + ⟪a, b⟫ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  rw [inner_eq, norm_sq_eq, norm_sq_eq]; unfold crs; ring

theorem cos_cornerAngle (p V q : Plane) :
    Real.cos (cornerAngle p V q) = ⟪p - V, q - V⟫ / (‖p - V‖ * ‖q - V‖) := by
  unfold cornerAngle EuclideanGeometry.angle
  exact InnerProductGeometry.cos_angle _ _

theorem sin_cornerAngle (p V q : Plane) :
    Real.sin (cornerAngle p V q) * (‖p - V‖ * ‖q - V‖) = |crs (V - p) (q - V)| := by
  unfold cornerAngle EuclideanGeometry.angle
  simp only [vsub_eq_sub]
  rw [InnerProductGeometry.sin_angle_mul_norm_mul_norm]
  have h1 : ⟪p - V, p - V⟫ = ‖V - p‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq, norm_sub_rev]
  have h2 : ⟪q - V, q - V⟫ = ‖q - V‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
  have h3 : ⟪p - V, q - V⟫ = -⟪V - p, q - V⟫ := by
    rw [← inner_neg_left, neg_sub]
  rw [h1, h2, h3]
  have := lagrange (V - p) (q - V)
  rw [← Real.sqrt_sq_eq_abs]
  congr 1
  nlinarith

theorem turn_cos_sin (p V q : Plane) (hp : p ≠ V) (hq : q ≠ V) :
    Real.cos (Real.pi - intAngle3 p V q) = ⟪V - p, q - V⟫ / (‖V - p‖ * ‖q - V‖) ∧
    Real.sin (Real.pi - intAngle3 p V q) = crs (V - p) (q - V) / (‖V - p‖ * ‖q - V‖) := by
  have hna : 0 < ‖V - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hp))
  have hnb : 0 < ‖q - V‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq)
  have hD : 0 < ‖V - p‖ * ‖q - V‖ := mul_pos hna hnb
  have hc := cos_cornerAngle p V q
  have hs := sin_cornerAngle p V q
  rw [norm_sub_rev p V] at hc hs
  have e1 : ⟪p - V, q - V⟫ = -⟪V - p, q - V⟫ := by
    rw [← inner_neg_left, neg_sub]
  rw [e1] at hc
  have hsin : Real.sin (cornerAngle p V q) = |crs (V - p) (q - V)| / (‖V - p‖ * ‖q - V‖) := by
    rw [eq_div_iff hD.ne']; exact hs
  unfold intAngle3
  rw [oriP_eq_crs]
  split_ifs with h
  · constructor
    · rw [Real.cos_pi_sub, hc]; ring
    · rw [Real.sin_pi_sub, hsin, abs_of_nonneg h]
  · push_neg at h
    constructor
    · have : Real.pi - (2 * Real.pi - cornerAngle p V q) = cornerAngle p V q - Real.pi := by ring
      rw [this, Real.cos_sub_pi, hc]; ring
    · have : Real.pi - (2 * Real.pi - cornerAngle p V q) = cornerAngle p V q - Real.pi := by ring
      rw [this, Real.sin_sub_pi, hsin, abs_of_neg h]; ring

end Erdos634.Draft.Wk48
