import Erdos634.Draft.BeesonRF22B

/-!
# Beeson (arXiv 1206.1974 v7), Lemma 11.9 repair: the two distance equations (internal working notes, an earlier work stream)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Lemma 11.9), Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

* `l119_geom`: `A` a corner, `R` on the ray `A B`, `X0`, `X1 = X0 + c1 (C - A)` on the ray `A C` (`X0` strictly between `A` and `X1`): the law of cosines for the triangles
  `R A X0` and `R A X1`, with `|A X1| = |A X0| + |X0 X1|`.
* `l119_scale`: with `2 a cos alpha = c`, `a = t K^2`, `c = t K M` the two equations become the integer-shaped equations `E1`, `E2` of `BeesonRF22A.l119_arith_r` after division by `t`.
-/

open Erdos634.Geometry

namespace Erdos634.Draft.BeesonRF22D

theorem l119_geom {A B C R X0 X1 : Plane} {T c1 r : ℝ} (hT : 0 < T) (hc1 : 0 < c1) (hr : 0 < r)
    (hR : R - A = r • (B - A)) (hX0 : X0 - A = T • (C - A)) (hX1 : X1 - X0 = c1 • (C - A)) :
    dist R X0 ^ 2 = dist R A ^ 2 + dist X0 A ^ 2 - 2 * dist R A * dist X0 A * Real.cos (cornerAngle B A C) ∧
    dist R X1 ^ 2 = dist R A ^ 2 + (dist X0 A + dist X0 X1) ^ 2 -
      2 * dist R A * (dist X0 A + dist X0 X1) * Real.cos (cornerAngle B A C) := by
  have hX1A : X1 - A = (T + c1) • (C - A) := by
    have : X1 - A = (X1 - X0) + (X0 - A) := by abel
    rw [this, hX1, hX0]; module
  have h0 := Erdos634.Draft.BeesonRF22B.cos_law_ray hr hT hR hX0
  have h1 := Erdos634.Draft.BeesonRF22B.cos_law_ray hr (by linarith : 0 < T + c1) hR hX1A
  have hn0 : dist X0 A = T * ‖C - A‖ := by
    rw [dist_eq_norm, hX0, norm_smul, Real.norm_of_nonneg hT.le]
  have hn1 : dist X1 A = (T + c1) * ‖C - A‖ := by
    rw [dist_eq_norm, hX1A, norm_smul, Real.norm_of_nonneg (by linarith)]
  have hn2 : dist X0 X1 = c1 * ‖C - A‖ := by
    rw [dist_comm, dist_eq_norm, hX1, norm_smul, Real.norm_of_nonneg hc1.le]
  have hsum : dist X1 A = dist X0 A + dist X0 X1 := by rw [hn0, hn1, hn2]; ring
  refine ⟨h0, ?_⟩
  rw [← hsum]; exact h1

theorem l119_scale {t K M x S l q n co : ℝ} (ht : 0 < t) (hK : 0 < K) (hco : 2 * (t * K ^ 2) * co = t * (K * M))
    (E1 : l ^ 2 = S ^ 2 + x ^ 2 - 2 * S * x * co) (E2 : n ^ 2 = S ^ 2 + (x + q) ^ 2 - 2 * S * (x + q) * co) :
    K * (S / t) ^ 2 + K * (x / t) ^ 2 = M * (S / t) * (x / t) + K * (l / t) ^ 2 ∧
    K * (S / t) ^ 2 + K * (x / t + q / t) ^ 2 = M * (S / t) * (x / t + q / t) + K * (n / t) ^ 2 := by
  have hco' : co = M / (2 * K) := by
    field_simp
    have : t * K * (2 * K * co - M) = 0 := by linear_combination hco
    have := (mul_eq_zero.mp this).resolve_left (mul_pos ht hK).ne'
    linarith
  subst hco'
  have ht' : t ≠ 0 := ht.ne'
  have hK' : K ≠ 0 := hK.ne'
  constructor
  · field_simp
    field_simp at E1
    linear_combination (-1 : ℝ) * E1 * 1
  · field_simp
    field_simp at E2
    linear_combination (-1 : ℝ) * E2 * 1

end Erdos634.Draft.BeesonRF22D

#print axioms Erdos634.Draft.BeesonRF22D.l119_geom
#print axioms Erdos634.Draft.BeesonRF22D.l119_scale
