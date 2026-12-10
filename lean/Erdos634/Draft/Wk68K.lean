import Mathlib
import Erdos634.Draft.Wk68J
import Erdos634.Draft.LaczFormalRG9Geo
import Erdos634.Draft.LaczFormalRG4AngleSum

/-!
# Wk68K: a convex polygon of Theorem 3.1 (iii) as a labelled rational polygon (item 15b, atom R9)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich, DCG 48 (2012) 330-372, p. 334-335 ("A can be decomposed into finitely many nonoverlapping rational symmetric trapezoids of angles delta and pi - delta"), DCG 19 (1998), Lemma 8.

`cond3_trapDecR`: let `P` be a convex polygon (`ConvPoly M`, counterclockwise, strictly convex) that is RATIONAL (sides pairwise commensurable), with `cos delta` rational, `delta != pi/2`,
`M - 2` angles equal to `delta` and two angles `m (pi - delta)`, `n (pi - delta)` (the printed condition (iii) of Theorem 3.1).  Then there is `u0 > 0` such that `P.carrier` is a finite union of RATIONAL symmetric
trapezoids (base and leg in `Q u0`, angles `pi - delta`, `delta`) with pairwise disjoint interiors.
Route: label the vertices `(1, 0)` (angle `delta`) and `(0, m)`, `(0, n)` (angle `m (pi - delta)`), balance `M - 2 = m + n` by the angle sum, `lemma8R`.
The case `delta = pi/2` (all angles right angles, a rectangle) is excluded here: it is the parallelogram case (ii) of the same theorem.
-/

namespace Erdos634.Draft.Wk68

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal.RG Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48
open Erdos634.Draft.Wk53

theorem conv_oriP_pos {M : ℕ} [NeZero M] (P : ConvPoly M) (i : Fin M) :
    0 < oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := ConvPoly.fin_facts P.three_le i
  have h := P.left (i - 1) (i + 1) (by intro h; exact f4 h) (by rw [f5]; exact f1)
  have key : oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) =
      cross2 (P.v (i - 1 + 1) - P.v (i - 1)) (P.v (i + 1) - P.v (i - 1)) := by
    rw [f5]; unfold oriP cross2; simp
  rw [key]; exact h

theorem conv_intAngle {M : ℕ} [NeZero M] (P : ConvPoly M) (j : Fin M) :
    intAngle (Erdos634.Draft.Wk45A.convLoop P).v j = P.angle j := by
  unfold intAngle
  have h : 0 ≤ oriP ((Erdos634.Draft.Wk45A.convLoop P).v (j - 1)) ((Erdos634.Draft.Wk45A.convLoop P).v j) ((Erdos634.Draft.Wk45A.convLoop P).v (j + 1)) :=
    (conv_oriP_pos P j).le
  rw [if_pos h]
  rfl

end Erdos634.Draft.Wk68
