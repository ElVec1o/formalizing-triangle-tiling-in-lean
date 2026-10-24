import Erdos634.Draft.LaczFormal9z4
import Erdos634.Draft.LaczFormal9z2

/-!
# Laczkovich DCG 48 (2012), Theorem 2.2: audit notes and witnesses for `Laczkovich9z4.thm22`

NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012), Thm 2.2), Beeson, Beeson-Zhang.  Formalization debt, not /goal progress.

Statement-match reading (register row V02), printed: "The set of those non-similar convex polygons which are not parallelograms and have a
regular tiling with congruent triangles is countable."  Lean `thm22`: `exists K : Set RegPoly, K.Countable /\ forall R, exists R' in K, SimSet R.carrier R'.carrier`.
* convex polygon: `ConvPoly M` is STRICTLY convex (all interior angles < pi, `M >= 3`); a polygon with a straight angle (a vertex in the interior of a side)
  is counted by the paper as an N-gon with fewer vertices, so nothing is lost.
* not a parallelogram: `M = 4` with `v0 + v2 = v1 + v3` excluded: exact.
* regular tiling with congruent triangles: `Regular3` = for some pair of distinct model vertices (alpha,beta / alpha,gamma / beta,gamma, via an
  angle-preserving vertex correspondence `idx`) the number of tile corners carrying the one angle equals the number carrying the other at every point of
  the plane.  Points that are not tile corners give 0 = 0, so this is the printed "at each vertex of the tiling".
* countability of non-similar classes: `K` is a countable set of representatives and every `RegPoly` is `SimSet`-similar to one (a similarity of the plane
  scaling distances by `r > 0`; `IsSim r f` as in `Laczkovich9z3`).  This is equivalent to countably many similarity classes.
Hypothesis witnesses below: `RegPoly` is inhabited (three different ones: the 10-tile hexagon, the regular octagon, the 204-tile octagon), so `thm22` is not
vacuous (`K` is nonempty), and `SimSet` is reflexive on them.  Not claimed: that these witnesses are pairwise non-similar.
-/
open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.TilePlacement Erdos634.Laczkovich9z3 Erdos634.Laczkovich9z4 Erdos634.Draft.LaczFormal.Thm21 Erdos634.Laczkovich9z2

namespace Erdos634.Laczkovich9z4Wit

/-- a pair-`(0,1)` regular dissection is `Regular3`. -/
theorem regular3_of_pq {N : ℕ} {C : CongruentRegionDissection N} (h : RegularPQ C) : Regular3 C := by
  obtain ⟨idx, hA, hc⟩ := h
  exact ⟨idx, hA, 0, 1, by decide, hc⟩

/-- `RegPoly` from any polygon tiling with `RegularPQ`, `M ≠ 4`. -/
def regPolyOf {N M : ℕ} [NeZero M] (T : PolyTiling N M) (h : RegularPQ T.C) (hM : M ≠ 4) : RegPoly where
  M := M
  P := T.P
  notPara := fun hh => hM hh.1
  tiling := ⟨N, T, rfl, regular3_of_pq h⟩

theorem simSet_refl (A : Set Plane) : SimSet A A := ⟨1, id, ⟨one_pos, fun x y => by simp⟩, by simp⟩

/-- witness 1: the 10-tile hexagon `hexT`. -/
theorem regPoly_hex : Nonempty RegPoly := by
  obtain ⟨T, hR, -⟩ := exists_concl6
  exact ⟨regPolyOf T hR (by decide)⟩

/-- witness 2: the regular octagon (8 tiles). -/
theorem regPoly_oct : Nonempty RegPoly := by
  obtain ⟨T, hR, -⟩ := exists_concl7
  exact ⟨regPolyOf T hR (by decide)⟩

/-- witness 3: the 204-tile octagon. -/
theorem regPoly_oct204 : Nonempty RegPoly := by
  obtain ⟨T, hR, -⟩ := exists_concl5
  exact ⟨regPolyOf T hR (by decide)⟩

/-- `thm22` is not vacuous: the representative set can be taken nonempty, and every witness is similar to a member of it. -/
theorem thm22_nonvacuous : ∃ K : Set RegPoly, K.Countable ∧ K.Nonempty ∧ ∀ R : RegPoly, ∃ R' ∈ K, SimSet R.P.carrier R'.P.carrier := by
  obtain ⟨K, hK, hall⟩ := thm22
  obtain ⟨R⟩ := regPoly_hex
  obtain ⟨R', hR', -⟩ := hall R
  exact ⟨K, hK, ⟨R', hR'⟩, hall⟩

end Erdos634.Laczkovich9z4Wit
#print axioms Erdos634.Laczkovich9z4.thm22
#print axioms Erdos634.Laczkovich9z4Wit.thm22_nonvacuous
#print axioms Erdos634.Laczkovich9z4Wit.regPoly_hex
#print axioms Erdos634.Laczkovich9z4Wit.regPoly_oct
#print axioms Erdos634.Laczkovich9z4Wit.regPoly_oct204
