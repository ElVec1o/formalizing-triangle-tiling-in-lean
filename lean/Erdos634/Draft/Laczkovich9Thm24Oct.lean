import Erdos634.Draft.LaczFormal9m

/-!
# Laczkovich9Thm24Oct (internal notes LEANPASS, 2026-12-10): a witness of Theorem 2.4 with `M = 8 >= 7`

Laczkovich, DCG 48 (2012), Theorem 2.4 (`Laczkovich9.thm24_2012`, `thm24_2012_csym`).  The listed witness `thm24_witness`
exercises only the trivial case `M = 4 <= 6`.  Here the hypothesis block of Theorem 2.4 is discharged on the regular octagon
tiled from its centre by 8 congruent isosceles triangles (`LaczFormal.IsoWit.octTiling : PolyTiling 8 8`, `RegularPQ` by
`octTiling_regular`), so `M = 8` and the first disjunct `M <= 6` is false: the theorem returns one of its three non-trivial
conclusions.  No new mathematics; the octagon tiling is the project's existing witness for Laczkovich's Theorem 3.4 (ii).
Credit: M. Laczkovich.  Internal check only.  Formalization debt, not progress on the /goal.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.TilePlacement Erdos634.RegionDissection Erdos634.Draft.TheoremPConditional
  Erdos634.Draft.LaczFormal Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal.RG

namespace Erdos634.Laczkovich9

open Erdos634.Draft.LaczFormal.IsoWit in
/-- Theorem 2.4 (literal central symmetry form) applied to the regular octagon tiling, `M = 8`: every hypothesis holds and
the trivial disjunct `M <= 6` is excluded, so a non-trivial conclusion holds. -/
theorem thm24_witness_oct :
    ((∀ i, octTiling.P.side i = octTiling.P.side 0) ∧ ∀ i, octTiling.P.angle i = octTiling.P.angle 0) ∨
      (RationalPoly octTiling.P ∧ CentSym octTiling.P) ∨
      (Comm (sideOpp octTiling.C.model 0) (sideOpp octTiling.C.model 1) ∧
        Comm (sideOpp octTiling.C.model 1) (sideOpp octTiling.C.model 2) ∧
        Comm (sideOpp octTiling.C.model 0) (sideOpp octTiling.C.model 2)) := by
  have h := thm24_2012_csym octTiling (by
    obtain ⟨idx, hA, hc⟩ := octTiling_regular
    exact ⟨idx, hA, Or.inl hc⟩)
  rcases h with h | h
  · exact absurd h (by norm_num)
  · exact h

end Erdos634.Laczkovich9

#print axioms Erdos634.Laczkovich9.thm24_witness_oct
