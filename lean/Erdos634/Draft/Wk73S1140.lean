import Erdos634.Draft.Wk73S1139

/-!
# Wk73S1140: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_25_2 : ∀ j, 42 ≤ j → j < 47 → crossP11 25 j = true :=
  range_of_all (lo := 42) (len := 5) (P := crossP11 25) (by decide +kernel)

theorem crossc11_25_3 : ∀ j, 47 ≤ j → j < 66 → crossP11 25 j = true :=
  range_of_all (lo := 47) (len := 19) (P := crossP11 25) (by decide +kernel)

theorem crossRow11_25 : ∀ j, 26 ≤ j → j < 66 → crossP11 25 j = true := (union_range (union_range (union_range crossc11_25_0 crossc11_25_1) crossc11_25_2) crossc11_25_3)

theorem crossc11_26_0 : ∀ j, 27 ≤ j → j < 42 → crossP11 26 j = true :=
  range_of_all (lo := 27) (len := 15) (P := crossP11 26) (by decide +kernel)

theorem crossc11_26_1 : ∀ j, 42 ≤ j → j < 43 → crossP11 26 j = true :=
  range_of_all (lo := 42) (len := 1) (P := crossP11 26) (by decide +kernel)

end Erdos634.Draft.Wk73
