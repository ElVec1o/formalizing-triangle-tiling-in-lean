import Mathlib
import Erdos634.Dissection

/-!
# Beeson-Zhang bridge (3), part A: the turning rule for the edge directions of a counterclockwise triangle

NOTE, UNAUDITED.  Credit: Beeson-Zhang (arXiv 2604.01314v1, Lemma 5.1 and Sect. 4), Beeson-Rosu, Laczkovich (DCG 48 (2012)),
Paliy, Zhang.  Formalization debt, not progress on the /goal outcomes.

`dirA v` is the direction (argument, as a `Real.Angle`) of a vector of the plane.  `turn_rule`: for points `p q r` with
`det (q - p, r - q) > 0` (left turn), `dirA (r - q) = dirA (q - p) + (pi - angle p q r)`.  This is the geometric fact behind
`BeesonZ51.tilePhi` (printed: "each turn is pi minus the interior angle").
-/

namespace Erdos634.Draft.BeesonZ60

open Erdos634.Geometry

/-- complex number of a plane vector. -/
def cx (v : Plane) : ℂ := ⟨v 0, v 1⟩

/-- direction (argument) of a plane vector, as an angle mod `2 pi`. -/
noncomputable def dirA (v : Plane) : Real.Angle := ((Complex.arg (cx v) : ℝ) : Real.Angle)

/-- cross product of two plane vectors. -/
def crs (v w : Plane) : ℝ := v 0 * w 1 - v 1 * w 0

theorem norm_cx (v : Plane) : ‖cx v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_apply]
  simp [cx, Fin.sum_univ_two, sq, Real.sqrt_eq_iff_mul_self_eq_of_pos]

theorem cx_ne {v : Plane} (h : v ≠ 0) : cx v ≠ 0 := by
  intro h0
  apply h
  have h1 : v 0 = 0 := by simpa [cx] using congrArg Complex.re h0
  have h2 : v 1 = 0 := by simpa [cx] using congrArg Complex.im h0
  ext i; fin_cases i <;> simp [h1, h2]

theorem inner_eq (v w : Plane) : inner ℝ v w = v 0 * w 0 + v 1 * w 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  ring

/-- **Turn rule.** For a left turn `p -> q -> r`, the direction of `r - q` is the direction of `q - p` plus `pi` minus the
interior angle at `q`. -/
theorem turn_rule (p q r : Plane) (hz : q - p ≠ 0) (hw : r - q ≠ 0) (hc : 0 < crs (q - p) (r - q)) :
    dirA (r - q) = dirA (q - p) + ((Real.pi - EuclideanGeometry.angle p q r : ℝ) : Real.Angle) := by
  set z := cx (q - p) with hzdef
  set w := cx (r - q) with hwdef
  have hz0 : z ≠ 0 := cx_ne hz
  have hw0 : w ≠ 0 := cx_ne hw
  have hzw : (starRingEnd ℂ) z * w ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr hz0) hw0
  have him : 0 < ((starRingEnd ℂ) z * w).im := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, hzdef, hwdef, cx, crs] at hc ⊢
    linarith
  have hre : ((starRingEnd ℂ) z * w).re = -(inner ℝ (p -ᵥ q) (r -ᵥ q)) := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, hzdef, hwdef, cx, vsub_eq_sub, inner_eq]
    simp only [PiLp.sub_apply]
    ring
  have hnorm : ‖(starRingEnd ℂ) z * w‖ = ‖p -ᵥ q‖ * ‖r -ᵥ q‖ := by
    rw [norm_mul, Complex.norm_conj, hzdef, hwdef, norm_cx, norm_cx, vsub_eq_sub, ← norm_neg (q - p)]
    simp
  have key : Complex.arg ((starRingEnd ℂ) z * w) = Real.pi - EuclideanGeometry.angle p q r := by
    rw [Complex.arg_of_im_pos him, hre, hnorm, EuclideanGeometry.angle, InnerProductGeometry.angle,
      show -(inner ℝ (p -ᵥ q) (r -ᵥ q)) / (‖p -ᵥ q‖ * ‖r -ᵥ q‖)
        = -(inner ℝ (p -ᵥ q) (r -ᵥ q) / (‖p -ᵥ q‖ * ‖r -ᵥ q‖)) by ring, Real.arccos_neg]
  have h2 : ((Complex.arg ((starRingEnd ℂ) z * w) : ℝ) : Real.Angle) = -(Complex.arg z : Real.Angle) + Complex.arg w := by
    rw [Complex.arg_mul_coe_angle ((map_ne_zero _).mpr hz0) hw0, Complex.arg_conj_coe_angle]
  rw [key] at h2
  unfold dirA
  rw [h2]; abel

end Erdos634.Draft.BeesonZ60
