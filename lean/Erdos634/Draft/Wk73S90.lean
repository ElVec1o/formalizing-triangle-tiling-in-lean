import Erdos634.Draft.Wk73P9i

/-!
# Wk73S90: cross conditions of the separating edges, rows for `n = 9`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(9, 3)` (36 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc9_0_0 : ∀ j, 1 ≤ j → j < 13 → crossP9 0 j = true :=
  range_of_all (lo := 1) (len := 12) (P := crossP9 0) (by decide +kernel)

theorem crossc9_0_1 : ∀ j, 13 ≤ j → j < 36 → crossP9 0 j = true :=
  range_of_all (lo := 13) (len := 23) (P := crossP9 0) (by decide +kernel)

theorem crossRow9_0 : ∀ j, 1 ≤ j → j < 36 → crossP9 0 j = true := (union_range crossc9_0_0 crossc9_0_1)

theorem crossc9_1_0 : ∀ j, 2 ≤ j → j < 15 → crossP9 1 j = true :=
  range_of_all (lo := 2) (len := 13) (P := crossP9 1) (by decide +kernel)

theorem crossc9_1_1 : ∀ j, 15 ≤ j → j < 36 → crossP9 1 j = true :=
  range_of_all (lo := 15) (len := 21) (P := crossP9 1) (by decide +kernel)

theorem crossRow9_1 : ∀ j, 2 ≤ j → j < 36 → crossP9 1 j = true := (union_range crossc9_1_0 crossc9_1_1)

end Erdos634.Draft.Wk73
