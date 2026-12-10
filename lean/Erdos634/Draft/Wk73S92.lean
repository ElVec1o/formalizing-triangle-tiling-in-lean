import Erdos634.Draft.Wk73S91

/-!
# Wk73S92: cross conditions of the separating edges, rows for `n = 9`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(9, 3)` (36 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc9_4_0 : ∀ j, 5 ≤ j → j < 26 → crossP9 4 j = true :=
  range_of_all (lo := 5) (len := 21) (P := crossP9 4) (by decide +kernel)

theorem crossc9_4_1 : ∀ j, 26 ≤ j → j < 36 → crossP9 4 j = true :=
  range_of_all (lo := 26) (len := 10) (P := crossP9 4) (by decide +kernel)

theorem crossRow9_4 : ∀ j, 5 ≤ j → j < 36 → crossP9 4 j = true := (union_range crossc9_4_0 crossc9_4_1)

theorem crossc9_5_0 : ∀ j, 6 ≤ j → j < 27 → crossP9 5 j = true :=
  range_of_all (lo := 6) (len := 21) (P := crossP9 5) (by decide +kernel)

theorem crossc9_5_1 : ∀ j, 27 ≤ j → j < 36 → crossP9 5 j = true :=
  range_of_all (lo := 27) (len := 9) (P := crossP9 5) (by decide +kernel)

theorem crossRow9_5 : ∀ j, 6 ≤ j → j < 36 → crossP9 5 j = true := (union_range crossc9_5_0 crossc9_5_1)

end Erdos634.Draft.Wk73
