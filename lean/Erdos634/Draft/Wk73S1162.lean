import Erdos634.Draft.Wk73S1161

/-!
# Wk73S1162: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_49_1 : ∀ j, 56 ≤ j → j < 66 → crossP11 49 j = true :=
  range_of_all (lo := 56) (len := 10) (P := crossP11 49) (by decide +kernel)

theorem crossRow11_49 : ∀ j, 50 ≤ j → j < 66 → crossP11 49 j = true := (union_range crossc11_49_0 crossc11_49_1)

theorem crossc11_50_0 : ∀ j, 51 ≤ j → j < 56 → crossP11 50 j = true :=
  range_of_all (lo := 51) (len := 5) (P := crossP11 50) (by decide +kernel)

theorem crossc11_50_1 : ∀ j, 56 ≤ j → j < 57 → crossP11 50 j = true :=
  range_of_all (lo := 56) (len := 1) (P := crossP11 50) (by decide +kernel)

theorem crossc11_50_2 : ∀ j, 57 ≤ j → j < 66 → crossP11 50 j = true :=
  range_of_all (lo := 57) (len := 9) (P := crossP11 50) (by decide +kernel)

theorem crossRow11_50 : ∀ j, 51 ≤ j → j < 66 → crossP11 50 j = true := (union_range (union_range crossc11_50_0 crossc11_50_1) crossc11_50_2)

end Erdos634.Draft.Wk73
