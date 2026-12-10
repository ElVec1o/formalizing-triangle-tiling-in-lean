import Erdos634.Draft.Wk73W12

/-!
# Wk73N12a: exact corner tests (`vtxOK`) for `n = 12`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  The corner data equal the exact corner formulas (exact zero tests).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem vtxc12_0 : ∀ j, 0 ≤ j → j < 4 → vtxP12 j = true :=
  range_of_all (lo := 0) (len := 4) (P := vtxP12) (by decide +kernel)

theorem vtxc12_1 : ∀ j, 4 ≤ j → j < 8 → vtxP12 j = true :=
  range_of_all (lo := 4) (len := 4) (P := vtxP12) (by decide +kernel)

theorem vtxc12_2 : ∀ j, 8 ≤ j → j < 12 → vtxP12 j = true :=
  range_of_all (lo := 8) (len := 4) (P := vtxP12) (by decide +kernel)

theorem vtxc12_3 : ∀ j, 12 ≤ j → j < 16 → vtxP12 j = true :=
  range_of_all (lo := 12) (len := 4) (P := vtxP12) (by decide +kernel)

end Erdos634.Draft.Wk73
