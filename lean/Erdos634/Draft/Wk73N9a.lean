import Erdos634.Draft.Wk73W9

/-!
# Wk73N9a: exact corner tests (`vtxOK`) for `n = 9`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(9, 3)` (36 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  The corner data equal the exact corner formulas (exact zero tests).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem vtxc9_0 : ∀ j, 0 ≤ j → j < 2 → vtxP9 j = true :=
  range_of_all (lo := 0) (len := 2) (P := vtxP9) (by decide +kernel)

theorem vtxc9_1 : ∀ j, 2 ≤ j → j < 4 → vtxP9 j = true :=
  range_of_all (lo := 2) (len := 2) (P := vtxP9) (by decide +kernel)

theorem vtxc9_2 : ∀ j, 4 ≤ j → j < 6 → vtxP9 j = true :=
  range_of_all (lo := 4) (len := 2) (P := vtxP9) (by decide +kernel)

theorem vtxc9_3 : ∀ j, 6 ≤ j → j < 8 → vtxP9 j = true :=
  range_of_all (lo := 6) (len := 2) (P := vtxP9) (by decide +kernel)

end Erdos634.Draft.Wk73
