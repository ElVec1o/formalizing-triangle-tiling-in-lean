import Erdos634.Draft.Wk73S118

/-!
# Wk73S119: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_3_6 : ∀ j, 19 ≤ j → j < 30 → crossP11 3 j = true :=
  range_of_all (lo := 19) (len := 11) (P := crossP11 3) (by decide +kernel)

theorem crossc11_3_7 : ∀ j, 30 ≤ j → j < 50 → crossP11 3 j = true :=
  range_of_all (lo := 30) (len := 20) (P := crossP11 3) (by decide +kernel)

theorem crossc11_3_8 : ∀ j, 50 ≤ j → j < 66 → crossP11 3 j = true :=
  range_of_all (lo := 50) (len := 16) (P := crossP11 3) (by decide +kernel)

theorem crossRow11_3 : ∀ j, 4 ≤ j → j < 66 → crossP11 3 j = true := (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range crossc11_3_0 crossc11_3_1) crossc11_3_2) crossc11_3_3) crossc11_3_4) crossc11_3_5) crossc11_3_6) crossc11_3_7) crossc11_3_8)

theorem crossc11_4_0 : ∀ j, 5 ≤ j → j < 6 → crossP11 4 j = true :=
  range_of_all (lo := 5) (len := 1) (P := crossP11 4) (by decide +kernel)

end Erdos634.Draft.Wk73
