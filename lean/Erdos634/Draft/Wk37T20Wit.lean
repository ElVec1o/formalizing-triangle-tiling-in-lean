import Mathlib
import Erdos634.Draft.Wk37T20
import Erdos634.Draft.LaczFormalIIcIsoWitM

/-!
# Wk37T20Wit: non-vacuity witness for `Wk37T20.thm20_iii` (2026-11-25)

NOTE, UNAUDITED beyond the build.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 20), Beeson-Zhang.
The hypotheses of `thm20_iii` (a `SimRD` whose region is the carrier of a strictly convex `ConvPoly`) are satisfied by the corpus's regular octagon tiling `IsoWit.octTiling`
(8 congruent triangles, so in particular similar, `ConvPoly 8`); the theorem is applied to it.  The hypothesis `r_P = 0` of `thm20_iv` is NOT witnessed here
(the angles of `oct` are not recorded in closed form in the corpus): named gap, no witness for (iv).
-/

namespace Erdos634.Draft.Wk37T20Wit

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.IsoWit Erdos634.Draft.LaczFormal.Thm21
open Erdos634.Draft.Wk37L19B Erdos634.Draft.Wk37T20

theorem thm20_iii_witness :
    ∃ (D : Erdos634.Draft.LaczFormal.RG.SimRD 8) (P : ConvPoly 8), D.region = P.carrier ∧
      rPoly P.angle ≤ rAng (D.model.angleAt 0) (D.model.angleAt 1) (D.model.angleAt 2) := by
  obtain ⟨idx, hidx, _⟩ := octTiling_regular
  let D : Erdos634.Draft.LaczFormal.RG.SimRD 8 :=
    { toRegionDissection := octTiling.C.toRegionDissection
      model := octTiling.C.model
      angles_match := fun i => ⟨idx i, fun v => hidx i v⟩ }
  have hreg : D.region = octTiling.P.carrier := octTiling.region_eq
  exact ⟨D, octTiling.P, hreg, thm20_iii D octTiling.P hreg⟩

end Erdos634.Draft.Wk37T20Wit

#print axioms Erdos634.Draft.Wk37T20Wit.thm20_iii_witness
