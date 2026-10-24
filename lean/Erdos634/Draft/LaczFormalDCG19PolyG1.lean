-- Draft/LaczFormalDCG19PolyG1.lean -- STEP 1 of `thm4_simple_polygon`: a Jordan-free definition of the region of a simple polygon (even-odd rule with the half-open
--   ray convention) and the ALGEBRAIC part of the ear decomposition: parity(P) = parity(P without the ear vertex v) + parity(triangle u v w) in ZMod 2, for EVERY point.
--   `crossc a b x` : the ray from x in direction +x_0 crosses the half-open edge [a,b); `parL` the crossing number of a closed vertex list; `parL_ear`.
--   `SimplePoly n` : vertices, non-adjacent edges disjoint, adjacent edges meet only at the shared vertex, positive signed area; `region` = boundary + odd crossing number.
--   NOT done (exact blockers in PROGRESS_THM4POLY.md): parity of a triangle = its open interior; local constancy of parity off the boundary; ear/diagonal existence.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19PolyF

open scoped Classical
open Erdos634.Geometry

namespace Erdos634.Draft.LaczFormal4

/-- The rightward ray from `x` crosses the half-open edge `[a, b)` (standard even-odd convention). -/
noncomputable def crossc (a b x : Plane) : ZMod 2 :=
  if ((a 1 ≤ x 1) ≠ (b 1 ≤ x 1)) ∧ x 0 < a 0 + (x 1 - a 1) * (b 0 - a 0) / (b 1 - a 1) then 1 else 0

theorem crossc_symm (a b x : Plane) : crossc a b x = crossc b a x := by
  unfold crossc
  by_cases h : a 1 = b 1
  · have : ¬ ((a 1 ≤ x 1) ≠ (b 1 ≤ x 1)) := by rw [h]; simp
    have : ¬ ((b 1 ≤ x 1) ≠ (a 1 ≤ x 1)) := by rw [h]; simp
    simp [*]
  · have hne : b 1 - a 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hne' : a 1 - b 1 ≠ 0 := sub_ne_zero.mpr h
    have e : a 0 + (x 1 - a 1) * (b 0 - a 0) / (b 1 - a 1) = b 0 + (x 1 - b 1) * (a 0 - b 0) / (a 1 - b 1) := by
      field_simp; ring
    rw [e]
    simp only [ne_comm, ne_eq]

/-- Crossing number (mod 2) of the closed polygonal curve through the list `l`. -/
noncomputable def parL (l : List Plane) (x : Plane) : ZMod 2 := ((l.zipWith (fun a b => crossc a b x) (l.rotate 1))).sum

theorem parL_ear (u v w : Plane) (R : List Plane) (x : Plane) :
    parL (u :: v :: w :: R) x = parL (u :: w :: R) x + (crossc u v x + crossc v w x + crossc w u x) := by
  unfold parL
  simp only [List.rotate_cons_succ, List.rotate_zero, List.zipWith_cons_cons, List.sum_cons]
  rw [crossc_symm w u]
  simp only [List.cons_append, List.zipWith_cons_cons, List.sum_cons]
  have key : ∀ p q r t : ZMod 2, p + (q + t) = r + t + (p + q + r) := by decide
  exact key _ _ _ _

/-- A simple polygon: vertices in order, non-adjacent edges disjoint, adjacent edges meet only at the shared vertex, positive orientation. -/
structure SimplePoly (n : ℕ) [NeZero n] where
  v : Fin n → Plane
  three_le : 3 ≤ n
  nonadj : ∀ i j : Fin n, j ≠ i → j ≠ i + 1 → j + 1 ≠ i → Disjoint (segment ℝ (v i) (v (i + 1))) (segment ℝ (v j) (v (j + 1)))
  adj : ∀ i : Fin n, segment ℝ (v i) (v (i + 1)) ∩ segment ℝ (v (i + 1)) (v (i + 2)) = {v (i + 1)}
  ccw : 0 < ∑ i : Fin n, ((v i 0) * (v (i + 1) 1) - (v (i + 1) 0) * (v i 1))

namespace SimplePoly
variable {n : ℕ} [NeZero n] (P : SimplePoly n)
/-- The boundary curve. -/
def boundary : Set Plane := ⋃ i, segment ℝ (P.v i) (P.v (i + 1))
/-- Crossing number mod 2. -/
noncomputable def par (x : Plane) : ZMod 2 := ∑ i : Fin n, crossc (P.v i) (P.v (i + 1)) x
/-- The closed region (even-odd rule). -/
def region : Set Plane := P.boundary ∪ {x | P.par x = 1}
end SimplePoly

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.crossc_symm
#print axioms Erdos634.Draft.LaczFormal4.parL_ear
