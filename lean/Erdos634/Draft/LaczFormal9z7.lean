import Erdos634.Draft.LaczFormal9z
import Erdos634.Draft.LaczFormal9z4

/-!
# Non-vacuity witness for Laczkovich DCG 48 (2012) Thm 2.2 (`Laczkovich9z4.thm22`)

NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012), Thm 2.2), Beeson, Beeson-Zhang.  Formalization debt, not /goal progress.

`RegPoly` (convex polygon, not a parallelogram, with a regular tiling by congruent triangles) is inhabited: the regular triangle of side 3 tiled by 9 equilateral tiles
(`Laczkovich9z.triTiling`, `RegularPQ`, hence `Regular3` with the pair `(0, 1)`), so `thm22` is not a statement about the empty set.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.Laczkovich9z4

namespace Erdos634.Laczkovich9z7

theorem regular3_tri : Regular3 Erdos634.Laczkovich9z.triTiling.C := by
  obtain ⟨idx, hA, hc⟩ := Erdos634.Laczkovich9z.tri_regular
  exact ⟨idx, hA, 0, 1, by decide, hc⟩

/-- a polygon in `RegPoly`: the side-3 equilateral triangle. -/
noncomputable def triReg : RegPoly :=
  ⟨3, Erdos634.Laczkovich9z.triPoly, fun h => absurd h.1 (by decide), ⟨9, Erdos634.Laczkovich9z.triTiling, rfl, regular3_tri⟩⟩

theorem regPoly_nonempty : Nonempty RegPoly := ⟨triReg⟩

end Erdos634.Laczkovich9z7

#print axioms Erdos634.Laczkovich9z7.regPoly_nonempty
