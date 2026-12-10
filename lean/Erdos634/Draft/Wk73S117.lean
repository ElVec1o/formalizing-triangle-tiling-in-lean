import Erdos634.Draft.Wk73S116

/-!
# Wk73S117: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_2_7 : ∀ j, 29 ≤ j → j < 49 → crossP11 2 j = true :=
  range_of_all (lo := 29) (len := 20) (P := crossP11 2) (by decide +kernel)

theorem crossc11_2_8 : ∀ j, 49 ≤ j → j < 66 → crossP11 2 j = true :=
  range_of_all (lo := 49) (len := 17) (P := crossP11 2) (by decide +kernel)

theorem crossRow11_2 : ∀ j, 3 ≤ j → j < 66 → crossP11 2 j = true := (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range crossc11_2_0 crossc11_2_1) crossc11_2_2) crossc11_2_3) crossc11_2_4) crossc11_2_5) crossc11_2_6) crossc11_2_7) crossc11_2_8)

theorem crossc11_3_0 : ∀ j, 4 ≤ j → j < 5 → crossP11 3 j = true :=
  range_of_all (lo := 4) (len := 1) (P := crossP11 3) (by decide +kernel)

theorem crossc11_3_1 : ∀ j, 5 ≤ j → j < 7 → crossP11 3 j = true :=
  range_of_all (lo := 5) (len := 2) (P := crossP11 3) (by decide +kernel)

end Erdos634.Draft.Wk73
