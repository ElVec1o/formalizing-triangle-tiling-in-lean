import Mathlib

/-!
# L95C Chart: a rational affine chart for the printed pictures of Laczkovich DM 140 (1995)  (Stage B, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94), Beeson (arXiv 1206.2229), Beeson-Zhang, Zhang, Roșu,
Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.

The chart.  A point of the plane is written `x e0 + y e1` where `e0, e1` are two UNIT vectors with `<e0, e1> = -g/2`
(so the angle between them has cosine `-g/2`).  Then `|x e0 + y e1|^2 = x^2 + y^2 - g x y` (`qf`).  For the pictures of Thm 2.4 the
angle between consecutive rays at the interior point is `gamma = (pi + alpha)/2`, `cos gamma = -sin(alpha/2) = -a0/2`, so `g = a0`;
for Thm 2.5, `gamma = 2 pi/3`, `g = 1`.  All squared lengths and all coordinates are RATIONAL; no floating point and no trigonometry
occurs.  Collinearity, parallelism, order along a line and "two open pieces share a point" are affine notions, so they are decided in
the chart; lengths (hence that a piece is a copy of the tile) are decided by the Gram form `qf`.  The chart is a faithful picture of
the Euclidean plane for `|g| < 2` (`qf_pos`: the Gram form is positive definite), i.e. there is a linear isometry onto the plane
sending `e0, e1` to two unit vectors at angle `arccos(-g/2)`.

Vocabulary used by the Stage B files:
* `TileCopy g a b csq k A B C`: the triangle `A B C` is a copy, scaled by `k`, of the tile with sides `a, b, c` (`csq = c^2`),
  with `A` the vertex of angle alpha (opposite the side `a = |BC|`), `B` of angle beta (opposite `b = |CA|`), `C` of angle gamma
  (opposite `c = |AB|`).  Defined by the three squared side lengths (SSS), so "it is a tile" is a computation, not an assumption.
* `IntTri`, `IntQuad`: `q` lies in the interior of the (non-degenerate) triangle / convex quadrilateral, expressed as a strictly
  positive convex combination of the vertices of a non-degenerate polygon.  (For a convex polygon in the plane the interior of the
  convex hull is exactly the set of strictly positive combinations; `ConvQuad` states that the four turns have one strict sign.)
-/

namespace Erdos634.L95C.Chart

abbrev Pt := ℚ × ℚ

/-- Gram form of the chart: `|x e0 + y e1|^2` for `<e0,e1> = -g/2`. -/
def qf (g : ℚ) (v : Pt) : ℚ := v.1 ^ 2 + v.2 ^ 2 - g * v.1 * v.2

/-- Squared distance of two chart points. -/
def dsq (g : ℚ) (p q : Pt) : ℚ := qf g (p.1 - q.1, p.2 - q.2)

/-- Inner product of two chart vectors (the polarisation of `qf`). -/
def ip (g : ℚ) (u v : Pt) : ℚ := u.1 * v.1 + u.2 * v.2 - g / 2 * (u.1 * v.2 + u.2 * v.1)

/-- Twice the signed area of the triangle `A B C` (chart units). -/
def cross3 (A B C : Pt) : ℚ := (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)

/-- The Gram form is positive definite when `|g| < 2`. -/
theorem qf_pos (g : ℚ) (hg : |g| < 2) (v : Pt) (hv : v ≠ (0, 0)) : 0 < qf g v := by
  obtain ⟨x, y⟩ := v
  have h1 : -2 < g := by have := neg_abs_le g; linarith
  have h2 : g < 2 := lt_of_le_of_lt (le_abs_self g) hg
  unfold qf
  simp only
  have hne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h; rw [not_or, not_not, not_not] at h; exact hv (by simp [h.1, h.2])
  rcases hne with h | h
  · have hx : 0 < x ^ 2 := by positivity
    nlinarith [sq_nonneg (y - g * x / 2), sq_nonneg x, mul_pos hx (show 0 < 4 - g ^ 2 by nlinarith)]
  · have hy : 0 < y ^ 2 := by positivity
    nlinarith [sq_nonneg (x - g * y / 2), sq_nonneg y, mul_pos hy (show 0 < 4 - g ^ 2 by nlinarith)]

/-- `A B C` is a copy, scaled by `k`, of the tile `(a, b, c)` (`csq = c^2`), `A` = alpha-vertex, `B` = beta-vertex, `C` = gamma-vertex. -/
def TileCopy (g a b csq k : ℚ) (A B C : Pt) : Prop :=
  dsq g B C = k ^ 2 * a ^ 2 ∧ dsq g C A = k ^ 2 * b ^ 2 ∧ dsq g A B = k ^ 2 * csq

/-- `q` is a point of the open triangle `A B C` (non-degenerate). -/
def IntTri (A B C q : Pt) : Prop :=
  cross3 A B C ≠ 0 ∧ ∃ l1 l2 l3 : ℚ, 0 < l1 ∧ 0 < l2 ∧ 0 < l3 ∧ l1 + l2 + l3 = 1 ∧
    q = (l1 * A.1 + l2 * B.1 + l3 * C.1, l1 * A.2 + l2 * B.2 + l3 * C.2)

/-- The four turns of the quadrilateral `A B C D` (in this cyclic order) have one strict sign: it is a convex quadrilateral. -/
def ConvQuad (A B C D : Pt) : Prop :=
  (0 < cross3 D A B ∧ 0 < cross3 A B C ∧ 0 < cross3 B C D ∧ 0 < cross3 C D A) ∨
  (cross3 D A B < 0 ∧ cross3 A B C < 0 ∧ cross3 B C D < 0 ∧ cross3 C D A < 0)

/-- `q` is a point of the open quadrilateral `A B C D`: a strictly positive combination of its four vertices (use with `ConvQuad`). -/
def IntQuad (A B C D q : Pt) : Prop :=
  cross3 A B C ≠ 0 ∧ ∃ l1 l2 l3 l4 : ℚ, 0 < l1 ∧ 0 < l2 ∧ 0 < l3 ∧ 0 < l4 ∧ l1 + l2 + l3 + l4 = 1 ∧
    q = (l1 * A.1 + l2 * B.1 + l3 * C.1 + l4 * D.1, l1 * A.2 + l2 * B.2 + l3 * C.2 + l4 * D.2)

end Erdos634.L95C.Chart
