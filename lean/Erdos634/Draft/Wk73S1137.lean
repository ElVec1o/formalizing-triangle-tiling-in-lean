import Erdos634.Draft.Wk73S1136

/-!
# Wk73S1137: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_22_3 : ∀ j, 55 ≤ j → j < 66 → crossP11 22 j = true :=
  range_of_all (lo := 55) (len := 11) (P := crossP11 22) (by decide +kernel)

theorem crossRow11_22 : ∀ j, 23 ≤ j → j < 66 → crossP11 22 j = true := (union_range (union_range (union_range crossc11_22_0 crossc11_22_1) crossc11_22_2) crossc11_22_3)

theorem crossc11_23_0 : ∀ j, 24 ≤ j → j < 39 → crossP11 23 j = true :=
  range_of_all (lo := 24) (len := 15) (P := crossP11 23) (by decide +kernel)

theorem crossc11_23_1 : ∀ j, 39 ≤ j → j < 40 → crossP11 23 j = true :=
  range_of_all (lo := 39) (len := 1) (P := crossP11 23) (by decide +kernel)

theorem crossc11_23_2 : ∀ j, 40 ≤ j → j < 45 → crossP11 23 j = true :=
  range_of_all (lo := 40) (len := 5) (P := crossP11 23) (by decide +kernel)

end Erdos634.Draft.Wk73
