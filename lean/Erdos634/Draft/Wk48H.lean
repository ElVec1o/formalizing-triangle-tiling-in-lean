import Erdos634.Draft.Wk48F

/-!
# Wk48H: the interior angle is determined by its cosine and sine of the turn (DCG 19 Lemma 7, atom ANG-3)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
`intAngle3_eq_of_cos_sin`: if `alpha in (0, 2 pi)` has `cos (pi - alpha) = <a,b>/(|a||b|)` and `sin (pi - alpha) = crs(a,b)/(|a||b|)`
(`a = V - p`, `b = q - V`), then `intAngle3 p V q = alpha`.  This is how the class of a vertex of the reduced polygon is read off from explicit coordinates
(the zig-zag): compare with `Wk48F.turn_cos_sin`, which gives the converse.
-/

namespace Erdos634.Draft.Wk48

open scoped Classical RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E

theorem angle_eq_of_cos_sin {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 2 * Real.pi) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 2 * Real.pi)
    (hc : Real.cos (Real.pi - α) = Real.cos (Real.pi - β)) (hs : Real.sin (Real.pi - α) = Real.sin (Real.pi - β)) :
    α = β := by
  have h1 : Real.cos (α - β) = 1 := by
    have : α - β = (Real.pi - β) - (Real.pi - α) := by ring
    rw [this, Real.cos_sub, ← hc, ← hs]
    nlinarith [Real.cos_sq_add_sin_sq (Real.pi - α)]
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp h1
  have hpi := Real.pi_pos
  have h2 : (k : ℝ) < 1 := by nlinarith
  have h3 : (-1 : ℝ) < k := by nlinarith
  have h4 : k = 0 := by
    have a : k < 1 := by exact_mod_cast h2
    have b : -1 < k := by exact_mod_cast h3
    omega
  rw [h4] at hk
  simp at hk
  linarith

theorem intAngle3_bounds (p V q : Plane) : 0 ≤ intAngle3 p V q ∧ intAngle3 p V q ≤ 2 * Real.pi := by
  have h0 : 0 ≤ cornerAngle p V q := EuclideanGeometry.angle_nonneg _ _ _
  have h1 : cornerAngle p V q ≤ Real.pi := EuclideanGeometry.angle_le_pi _ _ _
  unfold intAngle3
  split_ifs <;> constructor <;> linarith [Real.pi_pos]

theorem intAngle3_eq_of_cos_sin (p V q : Plane) (hp : p ≠ V) (hq : q ≠ V) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 2 * Real.pi)
    (hc : Real.cos (Real.pi - α) = ⟪V - p, q - V⟫ / (‖V - p‖ * ‖q - V‖))
    (hs : Real.sin (Real.pi - α) = crs (V - p) (q - V) / (‖V - p‖ * ‖q - V‖)) :
    intAngle3 p V q = α := by
  obtain ⟨c, s⟩ := turn_cos_sin p V q hp hq
  obtain ⟨b0, b1⟩ := intAngle3_bounds p V q
  exact (angle_eq_of_cos_sin hα0 hα1 b0 b1 (hc.trans c.symm) (hs.trans s.symm)).symm

/-- witness (convex corner): the path `(-1,0), (0,0), (0,1)` turns left by `pi/2`; interior angle `pi/2`. -/
theorem intAngle3_left_right_angle : intAngle3 !₂[-1, 0] !₂[0, 0] !₂[0, 1] = Real.pi / 2 := by
  have hp : (!₂[-1, 0] : Plane) ≠ !₂[0, 0] := by
    intro h; have := congrArg (fun x : Plane => x 0) h; simp at this
  have hq : (!₂[0, 1] : Plane) ≠ !₂[0, 0] := by
    intro h; have := congrArg (fun x : Plane => x 1) h; simp at this
  apply intAngle3_eq_of_cos_sin _ _ _ hp hq _ (by positivity) (by linarith [Real.pi_pos])
  · have : ‖(!₂[0, 0] : Plane) - !₂[-1, 0]‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
    have h2 : ‖(!₂[0, 1] : Plane) - !₂[0, 0]‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
    rw [this, h2, inner_eq]; simp
  · have : ‖(!₂[0, 0] : Plane) - !₂[-1, 0]‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
    have h2 : ‖(!₂[0, 1] : Plane) - !₂[0, 0]‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
    rw [this, h2]; simp [crs]

/-- witness (reflex corner): the path `(-1,0), (0,0), (0,-1)` turns right by `pi/2`; interior angle `3 pi / 2`. -/
theorem intAngle3_right_reflex : intAngle3 !₂[-1, 0] !₂[0, 0] !₂[0, -1] = 3 * Real.pi / 2 := by
  have hp : (!₂[-1, 0] : Plane) ≠ !₂[0, 0] := by
    intro h; have := congrArg (fun x : Plane => x 0) h; simp at this
  have hq : (!₂[0, -1] : Plane) ≠ !₂[0, 0] := by
    intro h; have := congrArg (fun x : Plane => x 1) h; simp at this
  have n1 : ‖(!₂[0, 0] : Plane) - !₂[-1, 0]‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  have n2 : ‖(!₂[0, -1] : Plane) - !₂[0, 0]‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  apply intAngle3_eq_of_cos_sin _ _ _ hp hq _ (by positivity) (by linarith [Real.pi_pos])
  · have e : Real.pi - 3 * Real.pi / 2 = -(Real.pi / 2) := by ring
    rw [e, Real.cos_neg, Real.cos_pi_div_two, n1, n2, inner_eq]; simp
  · have e : Real.pi - 3 * Real.pi / 2 = -(Real.pi / 2) := by ring
    rw [e, Real.sin_neg, Real.sin_pi_div_two, n1, n2]; simp [crs]

/-- negative control: the left and the right corner on the same incoming edge are different angles (`pi/2 != 3 pi/2`), so `intAngle3` does distinguish turns. -/
theorem intAngle3_left_ne_right : intAngle3 !₂[-1, 0] !₂[0, 0] !₂[0, 1] ≠ intAngle3 !₂[-1, 0] !₂[0, 0] !₂[0, -1] := by
  rw [intAngle3_left_right_angle, intAngle3_right_reflex]
  intro h; linarith [Real.pi_pos]

end Erdos634.Draft.Wk48
