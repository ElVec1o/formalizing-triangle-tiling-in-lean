import Erdos634.Draft.Wk73N10b

/-!
# Wk73N10c: exact corner tests (`vtxOK`) for `n = 10`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(10, 4)` (50 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  The corner data equal the exact corner formulas (exact zero tests).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem vtxc10_8 : ∀ j, 32 ≤ j → j < 36 → vtxP10 j = true :=
  range_of_all (lo := 32) (len := 4) (P := vtxP10) (by decide +kernel)

theorem vtxc10_9 : ∀ j, 36 ≤ j → j < 40 → vtxP10 j = true :=
  range_of_all (lo := 36) (len := 4) (P := vtxP10) (by decide +kernel)

theorem vtxc10_10 : ∀ j, 40 ≤ j → j < 44 → vtxP10 j = true :=
  range_of_all (lo := 40) (len := 4) (P := vtxP10) (by decide +kernel)

theorem vtxc10_11 : ∀ j, 44 ≤ j → j < 48 → vtxP10 j = true :=
  range_of_all (lo := 44) (len := 4) (P := vtxP10) (by decide +kernel)

end Erdos634.Draft.Wk73
