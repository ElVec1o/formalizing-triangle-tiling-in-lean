import Erdos634.Draft.Wk73W10

/-!
# Wk73N10a: exact corner tests (`vtxOK`) for `n = 10`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(10, 4)` (50 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  The corner data equal the exact corner formulas (exact zero tests).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem vtxc10_0 : ∀ j, 0 ≤ j → j < 4 → vtxP10 j = true :=
  range_of_all (lo := 0) (len := 4) (P := vtxP10) (by decide +kernel)

theorem vtxc10_1 : ∀ j, 4 ≤ j → j < 8 → vtxP10 j = true :=
  range_of_all (lo := 4) (len := 4) (P := vtxP10) (by decide +kernel)

theorem vtxc10_2 : ∀ j, 8 ≤ j → j < 12 → vtxP10 j = true :=
  range_of_all (lo := 8) (len := 4) (P := vtxP10) (by decide +kernel)

theorem vtxc10_3 : ∀ j, 12 ≤ j → j < 16 → vtxP10 j = true :=
  range_of_all (lo := 12) (len := 4) (P := vtxP10) (by decide +kernel)

end Erdos634.Draft.Wk73
