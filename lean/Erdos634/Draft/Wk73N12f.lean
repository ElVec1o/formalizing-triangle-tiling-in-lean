import Erdos634.Draft.Wk73N12e

/-!
# Wk73N12f: exact corner tests (`vtxOK`) for `n = 12`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  The corner data equal the exact corner formulas (exact zero tests).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem vtxc12_20 : ∀ j, 80 ≤ j → j < 84 → vtxP12 j = true :=
  range_of_all (lo := 80) (len := 4) (P := vtxP12) (by decide +kernel)

end Erdos634.Draft.Wk73
