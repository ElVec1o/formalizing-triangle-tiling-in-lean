import Erdos634.Draft.Wk73S1120

/-!
# Wk73S1121: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_9_6 : ∀ j, 65 ≤ j → j < 66 → crossP11 9 j = true :=
  range_of_all (lo := 65) (len := 1) (P := crossP11 9) (by decide +kernel)

theorem crossRow11_9 : ∀ j, 10 ≤ j → j < 66 → crossP11 9 j = true := (union_range (union_range (union_range (union_range (union_range (union_range crossc11_9_0 crossc11_9_1) crossc11_9_2) crossc11_9_3) crossc11_9_4) crossc11_9_5) crossc11_9_6)

theorem crossc11_10_0 : ∀ j, 11 ≤ j → j < 14 → crossP11 10 j = true :=
  range_of_all (lo := 11) (len := 3) (P := crossP11 10) (by decide +kernel)

theorem crossc11_10_1 : ∀ j, 14 ≤ j → j < 15 → crossP11 10 j = true :=
  range_of_all (lo := 14) (len := 1) (P := crossP11 10) (by decide +kernel)

theorem crossc11_10_2 : ∀ j, 15 ≤ j → j < 26 → crossP11 10 j = true :=
  range_of_all (lo := 15) (len := 11) (P := crossP11 10) (by decide +kernel)

end Erdos634.Draft.Wk73
