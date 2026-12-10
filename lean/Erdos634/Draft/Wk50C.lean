import Erdos634.Draft.Wk50B2

/-!
# Wk50C: corners in a frame (DCG 19 Lemma 7, atoms R3a/R3b, the generic tool)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
* `vv u = - J u` (the clockwise partner of the unit vector `u`); `crs u (vv u) = -1`.
* `corner_frame`: the interior angle at `V` of the corner with incoming side `s (x1 u + y1 vv)` and outgoing side `t (x2 u + y2 vv)` (`s, t > 0`, unit coordinates)
  is the angle `alpha in (0, 2 pi)` whose turn `pi - alpha` has cosine `x1 x2 + y1 y2` and sine `y1 x2 - x1 y2`.
* `intAngle3_ray`: moving an endpoint of a corner along its own ray (by a positive factor) does not change the interior angle (the unchanged angles of R3b).
-/

namespace Erdos634.Draft.Wk50

open scoped Classical RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48

/-- the unit normal `- J u`, so that the frame `(u, vv u)` is clockwise -/
def vv (u : Plane) : Plane := !₂[u 1, -(u 0)]

theorem vv_0 (u : Plane) : vv u 0 = u 1 := by simp [vv]
theorem vv_1 (u : Plane) : vv u 1 = -(u 0) := by simp [vv]

theorem comb_0 (u : Plane) (x y : ℝ) : (x • u + y • vv u) 0 = x * u 0 + y * u 1 := by
  simp [vv_0]
theorem comb_1 (u : Plane) (x y : ℝ) : (x • u + y • vv u) 1 = x * u 1 - y * u 0 := by
  simp [vv_1]; ring

theorem norm_comb {u : Plane} (hu : ‖u‖ = 1) (x y : ℝ) : ‖x • u + y • vv u‖ ^ 2 = x ^ 2 + y ^ 2 := by
  have h := norm_sq_eq u
  rw [hu] at h
  rw [norm_sq_eq, comb_0, comb_1]
  nlinarith [h]

theorem inner_comb {u : Plane} (hu : ‖u‖ = 1) (x1 y1 x2 y2 : ℝ) :
    ⟪x1 • u + y1 • vv u, x2 • u + y2 • vv u⟫ = x1 * x2 + y1 * y2 := by
  have h := norm_sq_eq u
  rw [hu] at h
  rw [inner_eq, comb_0, comb_1, comb_0, comb_1]
  have h' : u 0 ^ 2 + u 1 ^ 2 = 1 := by linarith
  linear_combination (x1 * x2 + y1 * y2) * h'

theorem crs_comb {u : Plane} (hu : ‖u‖ = 1) (x1 y1 x2 y2 : ℝ) :
    crs (x1 • u + y1 • vv u) (x2 • u + y2 • vv u) = y1 * x2 - x1 * y2 := by
  have h := norm_sq_eq u
  rw [hu] at h
  unfold crs
  rw [comb_0, comb_1, comb_0, comb_1]
  have h' : u 0 ^ 2 + u 1 ^ 2 = 1 := by linarith
  linear_combination (y1 * x2 - x1 * y2) * h'

theorem norm_comb_pos {u : Plane} (hu : ‖u‖ = 1) {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) (s : ℝ) (hs : 0 < s) :
    ‖s • (x • u + y • vv u)‖ = s := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  have := norm_comb hu x y
  rw [h] at this
  have h0 := norm_nonneg (x • u + y • vv u)
  have : ‖x • u + y • vv u‖ = 1 := by nlinarith
  rw [this, mul_one]

/-- **the interior angle of a corner given in the frame** -/
theorem corner_frame {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {s t x1 y1 x2 y2 α : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h1 : x1 ^ 2 + y1 ^ 2 = 1) (h2 : x2 ^ 2 + y2 ^ 2 = 1) (hα0 : 0 < α) (hα1 : α < 2 * Real.pi)
    (hc : Real.cos (Real.pi - α) = x1 * x2 + y1 * y2) (hsn : Real.sin (Real.pi - α) = y1 * x2 - x1 * y2) :
    intAngle3 (V - s • (x1 • u + y1 • vv u)) V (V + t • (x2 • u + y2 • vv u)) = α := by
  have ea : V - (V - s • (x1 • u + y1 • vv u)) = s • (x1 • u + y1 • vv u) := by abel
  have eb : V + t • (x2 • u + y2 • vv u) - V = t • (x2 • u + y2 • vv u) := by abel
  have hp : V - s • (x1 • u + y1 • vv u) ≠ V := by
    intro h
    have : s • (x1 • u + y1 • vv u) = 0 := by
      have := congrArg (fun z => V - z) h
      simpa using this
    have n := norm_comb_pos hu h1 s hs
    rw [this, norm_zero] at n
    exact hs.ne n
  have hq : V + t • (x2 • u + y2 • vv u) ≠ V := by
    intro h
    have : t • (x2 • u + y2 • vv u) = 0 := by simpa using h
    have n := norm_comb_pos hu h2 t ht
    rw [this, norm_zero] at n
    exact ht.ne n
  apply intAngle3_eq_of_cos_sin _ _ _ hp hq α hα0 hα1
  · rw [ea, eb, norm_comb_pos hu h1 s hs, norm_comb_pos hu h2 t ht, inner_smul_left, inner_smul_right, inner_comb hu, hc]
    simp only [conj_trivial]
    field_simp
  · rw [ea, eb, norm_comb_pos hu h1 s hs, norm_comb_pos hu h2 t ht, hsn]
    unfold crs
    simp only [PiLp.smul_apply, smul_eq_mul]
    have := crs_comb hu x1 y1 x2 y2
    unfold crs at this
    have e : s * (x1 • u + y1 • vv u) 0 * (t * (x2 • u + y2 • vv u) 1) - s * (x1 • u + y1 • vv u) 1 * (t * (x2 • u + y2 • vv u) 0)
        = s * t * ((x1 • u + y1 • vv u) 0 * (x2 • u + y2 • vv u) 1 - (x1 • u + y1 • vv u) 1 * (x2 • u + y2 • vv u) 0) := by ring
    rw [e, this]
    field_simp

/-- moving the end points of a corner along their own rays does not change the interior angle -/
theorem intAngle3_ray (p V q p' q' : Plane) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hp : p' - V = s • (p - V)) (hq : q' - V = t • (q - V)) :
    intAngle3 p' V q' = intAngle3 p V q := by
  have e1 : V - p' = s • (V - p) := by
    have : V - p' = -(p' - V) := by abel
    rw [this, hp]; module
  have e2 : oriP p' V q' = s * t * oriP p V q := by
    rw [Wk48.oriP_eq_crs, Wk48.oriP_eq_crs, e1, hq]
    unfold crs; simp only [PiLp.smul_apply, smul_eq_mul]; ring
  have e3 : cornerAngle p' V q' = cornerAngle p V q := by
    unfold cornerAngle EuclideanGeometry.angle
    simp only [vsub_eq_sub]
    rw [hp, hq, InnerProductGeometry.angle_smul_left_of_pos _ _ hs, InnerProductGeometry.angle_smul_right_of_pos _ _ ht]
  unfold intAngle3
  rw [e3]
  have hst : 0 < s * t := mul_pos hs ht
  by_cases h : 0 ≤ oriP p V q
  · rw [if_pos h, if_pos (by rw [e2]; exact mul_nonneg hst.le h)]
  · rw [if_neg h, if_neg (by rw [e2]; intro h'; exact h (nonneg_of_mul_nonneg_right h' hst))]

end Erdos634.Draft.Wk50
