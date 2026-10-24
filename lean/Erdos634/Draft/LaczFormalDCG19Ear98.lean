-- Draft/LaczFormalDCG19Ear98.lean -- `thm4_simple_polygon_print`: the final statement of Laczkovich DCG 19 (1998), Theorem 4 for simple polygons, with the comparison to the print in the docstring.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear97

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4

namespace Erdos634.Draft.LaczFormal4E

/-- **Laczkovich, DCG 19 (1998), Theorem 4, for every simple polygon** (`SimpleLoop` on `k ≥ 3` vertices with injective vertex map; for `k ≥ 4` injectivity is automatic, `inj_P`):
the set `TriplesR R` of ordered angle triples of irregular similar-triangle dissections of the closed polygon region `R = loopRegion P` is finite with at most `c · k⁶` elements,
`c = 144·121⁴ + 2101⁴`.

COMPARISON WITH THE PRINT (DCG 19 (1998), p. 414-415; internal working notes §11): the print states `s₂(A) ≤ c n⁶` for every polygon A, `n` = number of vertices, `c` an absolute constant (unspecified), `s₂(A)` = number of
distinct NON-SIMILAR triangles Δ such that A has an irregular tiling with triangles similar to Δ.  Differences: (1) `c` is explicit here; (2) the counted set is the set of ORDERED angle triples (each triangle class
counted up to 6 times), so the Lean count is ≥ `s₂`; (3) here `k` is the number of vertices of the loop, which may include straight (180°) vertices, while the print's `n` counts true vertices only — the
proof bounds the number of true corners (`cornerSet`) by `k` and is stated in `k`, so for polygons with straight vertices the bound is weaker than the printed `n⁶` bound; (4) "polygon" = simple polygon given as a
`SimpleLoop` (non-adjacent edges disjoint, adjacent edges meeting only at the shared vertex) with injective vertex map; its region is the closure of the set where the (integer-valued) winding number is nonzero;
(5) regular tilings, the printed definition of `s₂` for A itself, and the existence of regular tilings are not part of this statement. -/
theorem thm4_simple_polygon_print {k : ℕ} [NeZero k] (hk : 3 ≤ k) (P : SimpleLoop k) (hinj : Function.Injective P.v) :
    (TriplesR (loopRegion P)).Finite ∧ (TriplesR (loopRegion P)).ncard ≤ (144 * 121 ^ 4 + 2101 ^ 4) * k ^ 6 :=
  thm4_simple_polygon_final hk P hinj

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.thm4_simple_polygon_print
