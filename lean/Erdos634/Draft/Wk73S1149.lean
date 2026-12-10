import Erdos634.Draft.Wk73S1148

/-!
# Wk73S1149: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_34_2 : ∀ j, 52 ≤ j → j < 57 → crossP11 34 j = true :=
  range_of_all (lo := 52) (len := 5) (P := crossP11 34) (by decide +kernel)

theorem crossc11_34_3 : ∀ j, 57 ≤ j → j < 66 → crossP11 34 j = true :=
  range_of_all (lo := 57) (len := 9) (P := crossP11 34) (by decide +kernel)

theorem crossRow11_34 : ∀ j, 35 ≤ j → j < 66 → crossP11 34 j = true := (union_range (union_range (union_range crossc11_34_0 crossc11_34_1) crossc11_34_2) crossc11_34_3)

theorem crossc11_35_0 : ∀ j, 36 ≤ j → j < 52 → crossP11 35 j = true :=
  range_of_all (lo := 36) (len := 16) (P := crossP11 35) (by decide +kernel)

theorem crossc11_35_1 : ∀ j, 52 ≤ j → j < 53 → crossP11 35 j = true :=
  range_of_all (lo := 52) (len := 1) (P := crossP11 35) (by decide +kernel)

end Erdos634.Draft.Wk73
