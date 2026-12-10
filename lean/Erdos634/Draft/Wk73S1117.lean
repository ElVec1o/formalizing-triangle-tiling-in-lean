import Erdos634.Draft.Wk73S1116

/-!
# Wk73S1117: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_7_5 : ∀ j, 23 ≤ j → j < 43 → crossP11 7 j = true :=
  range_of_all (lo := 23) (len := 20) (P := crossP11 7) (by decide +kernel)

theorem crossc11_7_6 : ∀ j, 43 ≤ j → j < 63 → crossP11 7 j = true :=
  range_of_all (lo := 43) (len := 20) (P := crossP11 7) (by decide +kernel)

theorem crossc11_7_7 : ∀ j, 63 ≤ j → j < 66 → crossP11 7 j = true :=
  range_of_all (lo := 63) (len := 3) (P := crossP11 7) (by decide +kernel)

theorem crossRow11_7 : ∀ j, 8 ≤ j → j < 66 → crossP11 7 j = true := (union_range (union_range (union_range (union_range (union_range (union_range (union_range crossc11_7_0 crossc11_7_1) crossc11_7_2) crossc11_7_3) crossc11_7_4) crossc11_7_5) crossc11_7_6) crossc11_7_7)

theorem crossc11_8_0 : ∀ j, 9 ≤ j → j < 10 → crossP11 8 j = true :=
  range_of_all (lo := 9) (len := 1) (P := crossP11 8) (by decide +kernel)

end Erdos634.Draft.Wk73
