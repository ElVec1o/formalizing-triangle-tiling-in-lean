import Erdos634.Draft.Wk73N10c

/-!
# Wk73N10d: exact corner tests (`vtxOK`) for `n = 10`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(10, 4)` (50 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  The corner data equal the exact corner formulas (exact zero tests).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem vtxc10_12 : ∀ j, 48 ≤ j → j < 50 → vtxP10 j = true :=
  range_of_all (lo := 48) (len := 2) (P := vtxP10) (by decide +kernel)

end Erdos634.Draft.Wk73
