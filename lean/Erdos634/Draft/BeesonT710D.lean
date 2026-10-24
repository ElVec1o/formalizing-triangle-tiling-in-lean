import Mathlib
import Erdos634.Draft.BeesonT710C

/-!
# Beeson 1206.1974v7 Theorem 7.10, construction half, part D: the biquadratic tiling (clause (ii), "if" direction)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974v7, Theorem 7.10 (ii): "Just divide ABC by its altitude BD and tile each half with a quadratic tiling"),
Beeson-Rosu, Zhang, Laczkovich, Herdt.  Formalization debt, not progress on the /goal outcomes.

For positive naturals `p, r` put `s = sqrt(p^2+r^2)`, `w = 1/s`.  The right triangle `H = (0,0),(ps,0),(0,rs)` (legs ps, rs) is cut by the altitude from the
right-angle vertex (foot `F = (p r^2 w, p^2 r w)`) into `S1 = F,(ps,0),(0,0)` and `S2 = F,(0,0),(0,rs)`; `S1` is the scale-`p` ladder of
`T1` and `S2` the scale-`r` ladder of `T2`, both congruent to the right triangle with legs `p, r`.  So `H` is dissected into `p*p + r*r` copies of that tile
(`biquadH`), and gluing the mirror image gives the isosceles triangle with base `2rs`, height `ps` (`tan` of its base angle = `p/r`) in `2(p^2+r^2)` tiles (`biquadISO`).
-/

namespace Erdos634.Draft.BeesonT710

open Erdos634.Geometry Erdos634.CertCoord Erdos634.MirrorGauge Erdos634.AreaDet Erdos634.Subdivision MeasureTheory

theorem dist_mk_eq {a b c d e f g h : ℝ} (hh : (a - c) ^ 2 + (b - d) ^ 2 = (e - g) ^ 2 + (f - h) ^ 2) :
    dist (mkPt a b) (mkPt c d) = dist (mkPt e f) (mkPt g h) :=
  Erdos634.SssCongruent.dist_of_sq (by rw [dist_sq_mkPt, dist_sq_mkPt]; exact hh)

section biquad

variable (p r w : ℝ)

/-- Foot of the altitude. -/
def Fx : ℝ := p * r ^ 2 * w
def Fy : ℝ := p ^ 2 * r * w
def Xs : ℝ := p * (p ^ 2 + r ^ 2) * w
def Ys : ℝ := r * (p ^ 2 + r ^ 2) * w

variable {p r w}

theorem Xs_pos (hp : 0 < p) (hr : 0 < r) (hw0 : 0 < w) : 0 < Xs p r w := by unfold Xs; positivity
theorem Ys_pos (hp : 0 < p) (hr : 0 < r) (hw0 : 0 < w) : 0 < Ys p r w := by unfold Ys; positivity

theorem det_T1 (hp : 0 < p) (hr : 0 < r) (hw : (p ^ 2 + r ^ 2) * w ^ 2 = 1) :
    det3 (Fx p r w) (Fy p r w) (Fx p r w + p ^ 2 * w) (Fy p r w - p * r * w)
      (Fx p r w - r ^ 2 * w) (Fy p r w - p * r * w) ≠ 0 := by
  have : det3 (Fx p r w) (Fy p r w) (Fx p r w + p ^ 2 * w) (Fy p r w - p * r * w)
      (Fx p r w - r ^ 2 * w) (Fy p r w - p * r * w) = -(p * r) := by
    simp only [det3, Fx, Fy]; linear_combination (-(p * r)) * hw
  rw [this]; exact neg_ne_zero.mpr (mul_pos hp hr).ne'

theorem det_T2 (hp : 0 < p) (hr : 0 < r) (hw : (p ^ 2 + r ^ 2) * w ^ 2 = 1) :
    det3 (Fx p r w) (Fy p r w) (Fx p r w - p * r * w) (Fy p r w - p ^ 2 * w)
      (Fx p r w - p * r * w) (Fy p r w + r ^ 2 * w) ≠ 0 := by
  have : det3 (Fx p r w) (Fy p r w) (Fx p r w - p * r * w) (Fy p r w - p ^ 2 * w)
      (Fx p r w - p * r * w) (Fy p r w + r ^ 2 * w) = -(p * r) := by
    simp only [det3, Fx, Fy]; linear_combination (-(p * r)) * hw
  rw [this]; exact neg_ne_zero.mpr (mul_pos hp hr).ne'

theorem det_S1 (hp : 0 < p) (hr : 0 < r) (hw : (p ^ 2 + r ^ 2) * w ^ 2 = 1) :
    det3 (Fx p r w) (Fy p r w) (Xs p r w) 0 0 0 = -(p ^ 3 * r) := by
  simp only [det3, Fx, Fy, Xs]; linear_combination (-(p ^ 3 * r)) * hw

theorem det_S2 (hp : 0 < p) (hr : 0 < r) (hw : (p ^ 2 + r ^ 2) * w ^ 2 = 1) :
    det3 (Fx p r w) (Fy p r w) 0 0 0 (Ys p r w) = -(p * r ^ 3) := by
  simp only [det3, Fx, Fy, Ys]; linear_combination (-(p * r ^ 3)) * hw

theorem det_HH (hp : 0 < p) (hr : 0 < r) (hw : (p ^ 2 + r ^ 2) * w ^ 2 = 1) (hw0 : 0 < w) :
    Xs p r w * Ys p r w = p * r * (p ^ 2 + r ^ 2) := by
  simp only [Xs, Ys]; linear_combination (p * r * (p ^ 2 + r ^ 2)) * hw

end biquad

end Erdos634.Draft.BeesonT710
