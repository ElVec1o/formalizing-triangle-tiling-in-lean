-- Draft/LaczFormalDCG19Ear55.lean -- `thm4_simple_polygon` (CONDITIONAL FORM): Laczkovich DCG 19 (1998), Theorem 4 for the region of a simple polygon, stated from `thm4_region`.
--   The region of a simple polygon is `loopRegion P = closure {z off the edges, winding number of P about z nonzero}` (Z-valued winding layer WN; for a ccw polygon = closure of {wind = 1}).
--   HYPOTHESES CARRIED (exactly what the unfinished part B5b would discharge): (i) a RegionDissection E of that region by N triangles (the ear/diagonal triangulation),
--   (ii) N > 0, (iii) the corner set of E is nonempty, (iv) the corner-angle sum hypothesis  sum dens < (#corners) * pi  (equals (n-2) pi for the n true corners of a simple polygon).
--   Conclusion: the set of angle triples of irregular similar-triangle dissections of the polygon is finite with ncard <= c (#corners)^6.
-- NOTE, UNAUDITED.  This is `thm4_region` with the polygon region identified; it is NOT the unconditional theorem.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear54
import Erdos634.Draft.LaczFormalDCG19PolyF

open scoped Classical
open MeasureTheory Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.LaczFormal.RG
open Erdos634.Draft.LaczFormal4

namespace Erdos634.Draft.LaczFormal4E

/-- The (closed) region bounded by a simple polygon. -/
def loopRegion {n : ℕ} [NeZero n] (P : SimpleLoop n) : Set Plane :=
  closure {z | z ∉ Erdos634.Draft.LaczFormal.WN.edgeSetP P.v ∧ Erdos634.Draft.LaczFormal.WN.windP P.v z ≠ 0}

theorem thm4_simple_polygon {n : ℕ} [NeZero n] (P : SimpleLoop n) {N' : ℕ} (E : RegionDissection N')
    (hreg : E.region = loopRegion P) (hN' : 0 < N') (hM : 0 < (cornerSet E).card)
    (hsum : ∑ X ∈ cornerSet E, dens E X < ((cornerSet E).card : ℝ) * Real.pi) :
    (TriplesR (loopRegion P)).Finite ∧ (TriplesR (loopRegion P)).ncard ≤ (144 * 121 ^ 4 + 2101 ^ 4) * (cornerSet E).card ^ 6 := by
  rw [← hreg]
  exact thm4_region E hN' hM hsum

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.thm4_simple_polygon
