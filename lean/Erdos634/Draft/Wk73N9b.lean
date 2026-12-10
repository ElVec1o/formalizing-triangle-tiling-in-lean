import Erdos634.Draft.Wk73N9a

/-!
# Wk73N9b: exact corner tests (`vtxOK`) for `n = 9`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(9, 3)` (36 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  The corner data equal the exact corner formulas (exact zero tests).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem vtxc9_4 : ∀ j, 8 ≤ j → j < 10 → vtxP9 j = true :=
  range_of_all (lo := 8) (len := 2) (P := vtxP9) (by decide +kernel)

theorem vtxc9_5 : ∀ j, 10 ≤ j → j < 12 → vtxP9 j = true :=
  range_of_all (lo := 10) (len := 2) (P := vtxP9) (by decide +kernel)

theorem vtxc9_6 : ∀ j, 12 ≤ j → j < 14 → vtxP9 j = true :=
  range_of_all (lo := 12) (len := 2) (P := vtxP9) (by decide +kernel)

theorem vtxc9_7 : ∀ j, 14 ≤ j → j < 16 → vtxP9 j = true :=
  range_of_all (lo := 14) (len := 2) (P := vtxP9) (by decide +kernel)

end Erdos634.Draft.Wk73
