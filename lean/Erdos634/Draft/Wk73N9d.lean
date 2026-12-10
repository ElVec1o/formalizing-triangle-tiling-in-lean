import Erdos634.Draft.Wk73N9c

/-!
# Wk73N9d: exact corner tests (`vtxOK`) for `n = 9`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(9, 3)` (36 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  The corner data equal the exact corner formulas (exact zero tests).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem vtxc9_12 : ∀ j, 24 ≤ j → j < 26 → vtxP9 j = true :=
  range_of_all (lo := 24) (len := 2) (P := vtxP9) (by decide +kernel)

theorem vtxc9_13 : ∀ j, 26 ≤ j → j < 28 → vtxP9 j = true :=
  range_of_all (lo := 26) (len := 2) (P := vtxP9) (by decide +kernel)

theorem vtxc9_14 : ∀ j, 28 ≤ j → j < 30 → vtxP9 j = true :=
  range_of_all (lo := 28) (len := 2) (P := vtxP9) (by decide +kernel)

theorem vtxc9_15 : ∀ j, 30 ≤ j → j < 32 → vtxP9 j = true :=
  range_of_all (lo := 30) (len := 2) (P := vtxP9) (by decide +kernel)

end Erdos634.Draft.Wk73
