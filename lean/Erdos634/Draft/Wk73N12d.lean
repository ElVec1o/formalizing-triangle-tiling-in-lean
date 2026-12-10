import Erdos634.Draft.Wk73N12c

/-!
# Wk73N12d: exact corner tests (`vtxOK`) for `n = 12`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  The corner data equal the exact corner formulas (exact zero tests).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem vtxc12_12 : ∀ j, 48 ≤ j → j < 52 → vtxP12 j = true :=
  range_of_all (lo := 48) (len := 4) (P := vtxP12) (by decide +kernel)

theorem vtxc12_13 : ∀ j, 52 ≤ j → j < 56 → vtxP12 j = true :=
  range_of_all (lo := 52) (len := 4) (P := vtxP12) (by decide +kernel)

theorem vtxc12_14 : ∀ j, 56 ≤ j → j < 60 → vtxP12 j = true :=
  range_of_all (lo := 56) (len := 4) (P := vtxP12) (by decide +kernel)

theorem vtxc12_15 : ∀ j, 60 ≤ j → j < 64 → vtxP12 j = true :=
  range_of_all (lo := 60) (len := 4) (P := vtxP12) (by decide +kernel)

end Erdos634.Draft.Wk73
