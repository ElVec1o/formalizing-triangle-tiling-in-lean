import Erdos634.Draft.Wk73N9d

/-!
# Wk73N9e: exact corner tests (`vtxOK`) for `n = 9`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(9, 3)` (36 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  The corner data equal the exact corner formulas (exact zero tests).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem vtxc9_16 : ∀ j, 32 ≤ j → j < 34 → vtxP9 j = true :=
  range_of_all (lo := 32) (len := 2) (P := vtxP9) (by decide +kernel)

theorem vtxc9_17 : ∀ j, 34 ≤ j → j < 36 → vtxP9 j = true :=
  range_of_all (lo := 34) (len := 2) (P := vtxP9) (by decide +kernel)

end Erdos634.Draft.Wk73
