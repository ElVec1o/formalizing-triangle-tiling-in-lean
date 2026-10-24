import Mathlib
import Erdos634.Draft.BeesonT710F
import Erdos634.Draft.BeesonMap36b

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i) / BM-L75: a real witness (p, r) = (1, 2), N = 10 -- chunk A: the tiling and its angles

NOTE, UNAUDITED.  2026-10-24.  Credit: Michael Beeson (1206.1974 v7 Lemma 7.5, Theorem 7.8, Theorem 7.10), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`BeesonT710.thm710_ii_if 1 2` gives a real `CongruentDissection N10` (N10 = 10) of the isosceles triangle `ISO sqrt5 (2 sqrt5)` by the right triangle with legs 1, 2.
Here: its model angles are `(alpha, beta, pi/2)` with `cos alpha = sqrt5/5`, `cos beta = 2 sqrt5/5`, its target angles are `(beta, beta, 2 alpha)`, and
`alpha` is an irrational multiple of `pi` (Niven, Mathlib `niven`, applied to `cos (2 alpha) = -3/5`).
-/

namespace Erdos634.Draft.BeesonL88

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.BeesonT710 Erdos634.Draft.LaczFormal Erdos634.Draft.TheoremPConditional

abbrev N10 : ℕ := (1 * 1 + 2 * 2) + (1 * 1 + 2 * 2)

theorem N10_eq : N10 = 10 := by norm_num [N10]

theorem s5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem s5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)

theorem dist_of_sq {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) (h : d ^ 2 = t ^ 2) : d = t :=
  (sq_eq_sq₀ hd ht).mp h

/-- cos of an angle with given three side lengths, in the form used below. -/
theorem angle_eq_of_cos {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ Real.pi) (hy : 0 ≤ y) (hy' : y ≤ Real.pi)
    (h : Real.cos x = Real.cos y) : x = y :=
  Real.injOn_cos ⟨hx, hx'⟩ ⟨hy, hy'⟩ h

theorem ang_bounds (p q r : Plane) : 0 ≤ EuclideanGeometry.angle p q r ∧ EuclideanGeometry.angle p q r ≤ Real.pi :=
  ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩

/-- Model of the witness: distances. -/
theorem model_dists (P0 P1 P2 : Plane) (h0 : P0 = mkPt 0 0) (h1 : P1 = mkPt 1 0) (h2 : P2 = mkPt 0 2) :
    dist P0 P1 = 1 ∧ dist P0 P2 = 2 ∧ dist P1 P2 = Real.sqrt 5 := by
  subst h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · refine dist_of_sq dist_nonneg (by norm_num) ?_
    rw [dist_sq_mkPt]; norm_num
  · refine dist_of_sq dist_nonneg (by norm_num) ?_
    rw [dist_sq_mkPt]; norm_num
  · refine dist_of_sq dist_nonneg s5_pos.le ?_
    rw [dist_sq_mkPt, s5_sq]; norm_num

/-- Target of the witness: distances (`X = sqrt5`, `Y = 2 sqrt5`). -/
theorem target_dists (T0 T1 T2 : Plane) (h0 : T0 = mkPt 0 (-(2 * Real.sqrt 5))) (h1 : T1 = mkPt (Real.sqrt 5) 0)
    (h2 : T2 = mkPt 0 (2 * Real.sqrt 5)) :
    dist T0 T1 = 5 ∧ dist T1 T2 = 5 ∧ dist T0 T2 = 4 * Real.sqrt 5 := by
  subst h0 h1 h2
  have hs := s5_sq
  refine ⟨?_, ?_, ?_⟩
  · refine dist_of_sq dist_nonneg (by norm_num) ?_
    rw [dist_sq_mkPt]; nlinarith
  · refine dist_of_sq dist_nonneg (by norm_num) ?_
    rw [dist_sq_mkPt]; nlinarith
  · refine dist_of_sq dist_nonneg (by linarith [s5_pos]) ?_
    rw [dist_sq_mkPt]; nlinarith

end Erdos634.Draft.BeesonL88
