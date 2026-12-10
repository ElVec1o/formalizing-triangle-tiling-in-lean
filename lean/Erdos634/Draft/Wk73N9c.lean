import Erdos634.Draft.Wk73N9b

/-!
# Wk73N9c: exact corner tests (`vtxOK`) for `n = 9`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(9, 3)` (36 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  The corner data equal the exact corner formulas (exact zero tests).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem vtxc9_8 : ∀ j, 16 ≤ j → j < 18 → vtxP9 j = true :=
  range_of_all (lo := 16) (len := 2) (P := vtxP9) (by decide +kernel)

theorem vtxc9_9 : ∀ j, 18 ≤ j → j < 20 → vtxP9 j = true :=
  range_of_all (lo := 18) (len := 2) (P := vtxP9) (by decide +kernel)

theorem vtxc9_10 : ∀ j, 20 ≤ j → j < 22 → vtxP9 j = true :=
  range_of_all (lo := 20) (len := 2) (P := vtxP9) (by decide +kernel)

theorem vtxc9_11 : ∀ j, 22 ≤ j → j < 24 → vtxP9 j = true :=
  range_of_all (lo := 22) (len := 2) (P := vtxP9) (by decide +kernel)

end Erdos634.Draft.Wk73
