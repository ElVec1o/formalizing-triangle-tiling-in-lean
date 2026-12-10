import Erdos634.Draft.Wk73S1143

/-!
# Wk73S1144: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_29_2 : ∀ j, 35 ≤ j → j < 51 → crossP11 29 j = true :=
  range_of_all (lo := 35) (len := 16) (P := crossP11 29) (by decide +kernel)

theorem crossc11_29_3 : ∀ j, 51 ≤ j → j < 66 → crossP11 29 j = true :=
  range_of_all (lo := 51) (len := 15) (P := crossP11 29) (by decide +kernel)

theorem crossRow11_29 : ∀ j, 30 ≤ j → j < 66 → crossP11 29 j = true := (union_range (union_range (union_range crossc11_29_0 crossc11_29_1) crossc11_29_2) crossc11_29_3)

theorem crossc11_30_0 : ∀ j, 31 ≤ j → j < 35 → crossP11 30 j = true :=
  range_of_all (lo := 31) (len := 4) (P := crossP11 30) (by decide +kernel)

theorem crossc11_30_1 : ∀ j, 35 ≤ j → j < 36 → crossP11 30 j = true :=
  range_of_all (lo := 35) (len := 1) (P := crossP11 30) (by decide +kernel)

end Erdos634.Draft.Wk73
