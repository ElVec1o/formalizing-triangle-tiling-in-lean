import Erdos634.Draft.Wk73S1114

/-!
# Wk73S1115: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_6_5 : ∀ j, 22 ≤ j → j < 33 → crossP11 6 j = true :=
  range_of_all (lo := 22) (len := 11) (P := crossP11 6) (by decide +kernel)

theorem crossc11_6_6 : ∀ j, 33 ≤ j → j < 53 → crossP11 6 j = true :=
  range_of_all (lo := 33) (len := 20) (P := crossP11 6) (by decide +kernel)

theorem crossc11_6_7 : ∀ j, 53 ≤ j → j < 66 → crossP11 6 j = true :=
  range_of_all (lo := 53) (len := 13) (P := crossP11 6) (by decide +kernel)

theorem crossRow11_6 : ∀ j, 7 ≤ j → j < 66 → crossP11 6 j = true := (union_range (union_range (union_range (union_range (union_range (union_range (union_range crossc11_6_0 crossc11_6_1) crossc11_6_2) crossc11_6_3) crossc11_6_4) crossc11_6_5) crossc11_6_6) crossc11_6_7)

theorem crossc11_7_0 : ∀ j, 8 ≤ j → j < 9 → crossP11 7 j = true :=
  range_of_all (lo := 8) (len := 1) (P := crossP11 7) (by decide +kernel)

end Erdos634.Draft.Wk73
