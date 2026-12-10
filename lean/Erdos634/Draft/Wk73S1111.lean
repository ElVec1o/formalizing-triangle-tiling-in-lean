import Erdos634.Draft.Wk73S1110

/-!
# Wk73S1111: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_4_5 : ∀ j, 20 ≤ j → j < 31 → crossP11 4 j = true :=
  range_of_all (lo := 20) (len := 11) (P := crossP11 4) (by decide +kernel)

theorem crossc11_4_6 : ∀ j, 31 ≤ j → j < 51 → crossP11 4 j = true :=
  range_of_all (lo := 31) (len := 20) (P := crossP11 4) (by decide +kernel)

theorem crossc11_4_7 : ∀ j, 51 ≤ j → j < 66 → crossP11 4 j = true :=
  range_of_all (lo := 51) (len := 15) (P := crossP11 4) (by decide +kernel)

theorem crossRow11_4 : ∀ j, 5 ≤ j → j < 66 → crossP11 4 j = true := (union_range (union_range (union_range (union_range (union_range (union_range (union_range crossc11_4_0 crossc11_4_1) crossc11_4_2) crossc11_4_3) crossc11_4_4) crossc11_4_5) crossc11_4_6) crossc11_4_7)

theorem crossc11_5_0 : ∀ j, 6 ≤ j → j < 7 → crossP11 5 j = true :=
  range_of_all (lo := 6) (len := 1) (P := crossP11 5) (by decide +kernel)

end Erdos634.Draft.Wk73
