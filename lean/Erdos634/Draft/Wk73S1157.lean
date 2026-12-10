import Erdos634.Draft.Wk73S1156

/-!
# Wk73S1157: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_42_2 : ∀ j, 49 ≤ j → j < 65 → crossP11 42 j = true :=
  range_of_all (lo := 49) (len := 16) (P := crossP11 42) (by decide +kernel)

theorem crossc11_42_3 : ∀ j, 65 ≤ j → j < 66 → crossP11 42 j = true :=
  range_of_all (lo := 65) (len := 1) (P := crossP11 42) (by decide +kernel)

theorem crossRow11_42 : ∀ j, 43 ≤ j → j < 66 → crossP11 42 j = true := (union_range (union_range (union_range crossc11_42_0 crossc11_42_1) crossc11_42_2) crossc11_42_3)

theorem crossc11_43_0 : ∀ j, 44 ≤ j → j < 49 → crossP11 43 j = true :=
  range_of_all (lo := 44) (len := 5) (P := crossP11 43) (by decide +kernel)

theorem crossc11_43_1 : ∀ j, 49 ≤ j → j < 50 → crossP11 43 j = true :=
  range_of_all (lo := 49) (len := 1) (P := crossP11 43) (by decide +kernel)

end Erdos634.Draft.Wk73
