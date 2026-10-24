import Mathlib
import Erdos634.Draft.L1990NC3J
import Erdos634.Draft.L1990NC2J

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 1 -- non-convex part NC3-K: witness for the proper-corner theorem

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 1; DCG 19 (1998)), Beeson-Zhang.

All hypotheses of `laczkovich1990_thm1_simplePolygon` hold for the L-shaped hexagon `hexLoop` (reflex vertex `(1,1)`) with its
three-tile dissection `DL`: `hexLoop` is an injective simple loop, `DL.region = loopRegion hexLoop`, and every vertex is a proper corner.
-/

open scoped Fin.NatCast
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.LaczFormal4E
open Erdos634.Draft.LaczFormal4 (DL)

namespace Erdos634.Laczkovich.L1990NC3

theorem hexLoop_corner : ∀ i : Fin 6, oriP (hexLoop.v (i - 1)) (hexLoop.v i) (hexLoop.v (i + 1)) ≠ 0 := by
  intro i
  have hv : hexLoop.v = hexV := rfl
  rw [hv]
  fin_cases i <;> simp [oriP, hexV, mkPt_zero, mkPt_one] <;> norm_num

/-- **Theorem 1 for the L-shaped hexagon, from the proper-corner theorem** (no `PolyHyp` hypothesis left). -/
theorem thm1_Lhexagon_corner :
    (∀ (e : Fin 6) (j : Fin 3) (l : Fin 3),
      Erdos634.Laczkovich.L1990G.DirRel (Erdos634.Laczkovich.L1990T1D.allAngles DL.toRegionDissection)
        (hexLoop.v (e + 1) - hexLoop.v e) (Erdos634.Laczkovich.L1990H.side (DL.toRegionDissection.tile j) l)) ∧
    (∀ (i : Fin 3) (k : Fin 3),
      (DL.toRegionDissection.tile i).pts k 0 ∈ Erdos634.Laczkovich.L1990NC2.thm1PolyField2 DL.toRegionDissection
        (fun i : Fin 6 => hexLoop.v i) (fun i : Fin 6 => hexLoop.v (i + 1)) ∧
      (DL.toRegionDissection.tile i).pts k 1 ∈ Erdos634.Laczkovich.L1990NC2.thm1PolyField2 DL.toRegionDissection
        (fun i : Fin 6 => hexLoop.v i) (fun i : Fin 6 => hexLoop.v (i + 1))) :=
  laczkovich1990_thm1_simplePolygon DL.toRegionDissection (by norm_num) hexLoop hexV_inj DL_region_eq_loopRegion hexLoop_corner

end Erdos634.Laczkovich.L1990NC3

#print axioms Erdos634.Laczkovich.L1990NC3.hexLoop_corner
#print axioms Erdos634.Laczkovich.L1990NC3.thm1_Lhexagon_corner
