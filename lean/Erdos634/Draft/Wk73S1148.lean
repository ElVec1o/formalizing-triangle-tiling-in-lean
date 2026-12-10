import Erdos634.Draft.Wk73S1147

/-!
# Wk73S1148: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_33_2 : ∀ j, 51 ≤ j → j < 56 → crossP11 33 j = true :=
  range_of_all (lo := 51) (len := 5) (P := crossP11 33) (by decide +kernel)

theorem crossc11_33_3 : ∀ j, 56 ≤ j → j < 66 → crossP11 33 j = true :=
  range_of_all (lo := 56) (len := 10) (P := crossP11 33) (by decide +kernel)

theorem crossRow11_33 : ∀ j, 34 ≤ j → j < 66 → crossP11 33 j = true := (union_range (union_range (union_range crossc11_33_0 crossc11_33_1) crossc11_33_2) crossc11_33_3)

theorem crossc11_34_0 : ∀ j, 35 ≤ j → j < 51 → crossP11 34 j = true :=
  range_of_all (lo := 35) (len := 16) (P := crossP11 34) (by decide +kernel)

theorem crossc11_34_1 : ∀ j, 51 ≤ j → j < 52 → crossP11 34 j = true :=
  range_of_all (lo := 51) (len := 1) (P := crossP11 34) (by decide +kernel)

end Erdos634.Draft.Wk73
