import Erdos634.Draft.Wk73S1112

/-!
# Wk73S1113: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_5_5 : ∀ j, 21 ≤ j → j < 32 → crossP11 5 j = true :=
  range_of_all (lo := 21) (len := 11) (P := crossP11 5) (by decide +kernel)

theorem crossc11_5_6 : ∀ j, 32 ≤ j → j < 52 → crossP11 5 j = true :=
  range_of_all (lo := 32) (len := 20) (P := crossP11 5) (by decide +kernel)

theorem crossc11_5_7 : ∀ j, 52 ≤ j → j < 66 → crossP11 5 j = true :=
  range_of_all (lo := 52) (len := 14) (P := crossP11 5) (by decide +kernel)

theorem crossRow11_5 : ∀ j, 6 ≤ j → j < 66 → crossP11 5 j = true := (union_range (union_range (union_range (union_range (union_range (union_range (union_range crossc11_5_0 crossc11_5_1) crossc11_5_2) crossc11_5_3) crossc11_5_4) crossc11_5_5) crossc11_5_6) crossc11_5_7)

theorem crossc11_6_0 : ∀ j, 7 ≤ j → j < 8 → crossP11 6 j = true :=
  range_of_all (lo := 7) (len := 1) (P := crossP11 6) (by decide +kernel)

end Erdos634.Draft.Wk73
