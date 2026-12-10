import Erdos634.Draft.Wk73S114

/-!
# Wk73S115: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_1_9 : ∀ j, 48 ≤ j → j < 66 → crossP11 1 j = true :=
  range_of_all (lo := 48) (len := 18) (P := crossP11 1) (by decide +kernel)

theorem crossRow11_1 : ∀ j, 2 ≤ j → j < 66 → crossP11 1 j = true := (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range crossc11_1_0 crossc11_1_1) crossc11_1_2) crossc11_1_3) crossc11_1_4) crossc11_1_5) crossc11_1_6) crossc11_1_7) crossc11_1_8) crossc11_1_9)

theorem crossc11_2_0 : ∀ j, 3 ≤ j → j < 4 → crossP11 2 j = true :=
  range_of_all (lo := 3) (len := 1) (P := crossP11 2) (by decide +kernel)

theorem crossc11_2_1 : ∀ j, 4 ≤ j → j < 6 → crossP11 2 j = true :=
  range_of_all (lo := 4) (len := 2) (P := crossP11 2) (by decide +kernel)

theorem crossc11_2_2 : ∀ j, 6 ≤ j → j < 8 → crossP11 2 j = true :=
  range_of_all (lo := 6) (len := 2) (P := crossP11 2) (by decide +kernel)

end Erdos634.Draft.Wk73
