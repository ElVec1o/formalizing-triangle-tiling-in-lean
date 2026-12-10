import Erdos634.Draft.Wk73S90

/-!
# Wk73S91: cross conditions of the separating edges, rows for `n = 9`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(9, 3)` (36 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc9_2_0 : ∀ j, 3 ≤ j → j < 16 → crossP9 2 j = true :=
  range_of_all (lo := 3) (len := 13) (P := crossP9 2) (by decide +kernel)

theorem crossc9_2_1 : ∀ j, 16 ≤ j → j < 36 → crossP9 2 j = true :=
  range_of_all (lo := 16) (len := 20) (P := crossP9 2) (by decide +kernel)

theorem crossRow9_2 : ∀ j, 3 ≤ j → j < 36 → crossP9 2 j = true := (union_range crossc9_2_0 crossc9_2_1)

theorem crossc9_3_0 : ∀ j, 4 ≤ j → j < 24 → crossP9 3 j = true :=
  range_of_all (lo := 4) (len := 20) (P := crossP9 3) (by decide +kernel)

theorem crossc9_3_1 : ∀ j, 24 ≤ j → j < 36 → crossP9 3 j = true :=
  range_of_all (lo := 24) (len := 12) (P := crossP9 3) (by decide +kernel)

theorem crossRow9_3 : ∀ j, 4 ≤ j → j < 36 → crossP9 3 j = true := (union_range crossc9_3_0 crossc9_3_1)

end Erdos634.Draft.Wk73
