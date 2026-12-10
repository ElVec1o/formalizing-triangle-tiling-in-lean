import Erdos634.Draft.Wk48F

/-!
# Wk48G: parallel sides at a (class 0, class 1) pair of consecutive vertices (DCG 19 Lemma 7, atom ANG-2)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
Print: "Let `i` be an index such that `delta_i = gamma` or `gamma + pi` and `delta_{i+1} = delta` or `delta + pi`.  Then the sides `V_{i-1} V_i` and `V_{i+1} V_{i+2}` are
parallel to each other."  `crs_zero_of_angle_sum`: for four consecutive points `p0 p1 p2 p3` (consecutive ones distinct), if the interior angles at `p1`, `p2`
add up to an integer multiple of `pi`, then `p1 - p0` and `p3 - p2` are parallel (`crs = 0`).  `parallel_sides`: the print's case `gamma + delta = pi`.
-/

namespace Erdos634.Draft.Wk48

open scoped Classical RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E

theorem crs_compose (a b c : Plane) :
    crs a b * ⟪b, c⟫ + ⟪a, b⟫ * crs b c = ‖b‖ ^ 2 * crs a c := by
  rw [inner_eq, inner_eq, norm_sq_eq]; unfold crs; ring

theorem crs_zero_of_angle_sum (p0 p1 p2 p3 : Plane) (h01 : p1 ≠ p0) (h12 : p2 ≠ p1) (h23 : p3 ≠ p2)
    (k : ℤ) (hk : intAngle3 p0 p1 p2 + intAngle3 p1 p2 p3 = k * Real.pi) :
    crs (p1 - p0) (p3 - p2) = 0 := by
  have hp1 : p0 ≠ p1 := Ne.symm h01
  obtain ⟨c1, s1⟩ := turn_cos_sin p0 p1 p2 hp1 h12
  obtain ⟨c2, s2⟩ := turn_cos_sin p1 p2 p3 (Ne.symm h12) h23
  have ha : 0 < ‖p1 - p0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h01)
  have hb : 0 < ‖p2 - p1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h12)
  have hc : 0 < ‖p3 - p2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h23)
  have hsin : Real.sin ((Real.pi - intAngle3 p0 p1 p2) + (Real.pi - intAngle3 p1 p2 p3)) = 0 := by
    have : (Real.pi - intAngle3 p0 p1 p2) + (Real.pi - intAngle3 p1 p2 p3) = ((2 - k : ℤ) : ℝ) * Real.pi := by
      push_cast; linarith
    rw [this]; exact Real.sin_int_mul_pi _
  rw [Real.sin_add, c1, s1, c2, s2] at hsin
  have hD : (‖p1 - p0‖ * ‖p2 - p1‖) * (‖p2 - p1‖ * ‖p3 - p2‖) ≠ 0 := by positivity
  have h' : (crs (p1 - p0) (p2 - p1) * ⟪p2 - p1, p3 - p2⟫ + ⟪p1 - p0, p2 - p1⟫ * crs (p2 - p1) (p3 - p2)) /
      ((‖p1 - p0‖ * ‖p2 - p1‖) * (‖p2 - p1‖ * ‖p3 - p2‖)) = 0 := by
    rw [← hsin]; field_simp
  rw [div_eq_zero_iff] at h'
  rcases h' with h | h
  · rw [crs_compose] at h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h (by positivity)
    · exact h
  · exact absurd h hD

/-- the print's case: classes `0` then `1` at consecutive vertices with `gamma + delta = pi`; the side before and the side after are parallel -/
theorem parallel_sides (γ δ : ℝ) (hsum : γ + δ = Real.pi) (p0 p1 p2 p3 : Plane)
    (h01 : p1 ≠ p0) (h12 : p2 ≠ p1) (h23 : p3 ≠ p2)
    (ha : intAngle3 p0 p1 p2 = γ ∨ intAngle3 p0 p1 p2 = γ + Real.pi)
    (hb : intAngle3 p1 p2 p3 = δ ∨ intAngle3 p1 p2 p3 = δ + Real.pi) :
    crs (p1 - p0) (p3 - p2) = 0 := by
  have hδ : δ = Real.pi - γ := by linarith
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact crs_zero_of_angle_sum p0 p1 p2 p3 h01 h12 h23 1 (by rw [ha, hb]; push_cast; linarith)
  · exact crs_zero_of_angle_sum p0 p1 p2 p3 h01 h12 h23 2 (by rw [ha, hb]; push_cast; linarith)
  · exact crs_zero_of_angle_sum p0 p1 p2 p3 h01 h12 h23 2 (by rw [ha, hb]; push_cast; linarith)
  · exact crs_zero_of_angle_sum p0 p1 p2 p3 h01 h12 h23 3 (by rw [ha, hb]; push_cast; linarith)

/-- negative control: the angle relation cannot be dropped.  For the path `(0,0), (1,0), (2,1), (2,3)` the first and last sides are `(1,0)` and `(0,2)`, not parallel
(`crs = 2`), so by `crs_zero_of_angle_sum` the two interior angles do not add up to an integer multiple of `pi`. -/
theorem crs_control : crs ((!₂[1, 0] : Plane) - !₂[0, 0]) ((!₂[2, 3] : Plane) - !₂[2, 1]) = 2 := by
  simp [crs]; norm_num

/-- witness: the right-angle path `(0,0), (1,0), (1,1), (0,1)` (angles `pi/2, pi/2`, `gamma = delta = pi/2`): first and last sides are parallel. -/
theorem crs_witness : crs ((!₂[1, 0] : Plane) - !₂[0, 0]) ((!₂[0, 1] : Plane) - !₂[1, 1]) = 0 := by
  simp [crs]

end Erdos634.Draft.Wk48
