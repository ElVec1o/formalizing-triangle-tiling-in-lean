import Erdos634.Draft.Wk73S1131

/-!
# Wk73S1132: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_18_3 : ∀ j, 35 ≤ j → j < 55 → crossP11 18 j = true :=
  range_of_all (lo := 35) (len := 20) (P := crossP11 18) (by decide +kernel)

theorem crossc11_18_4 : ∀ j, 55 ≤ j → j < 66 → crossP11 18 j = true :=
  range_of_all (lo := 55) (len := 11) (P := crossP11 18) (by decide +kernel)

theorem crossRow11_18 : ∀ j, 19 ≤ j → j < 66 → crossP11 18 j = true := (union_range (union_range (union_range (union_range crossc11_18_0 crossc11_18_1) crossc11_18_2) crossc11_18_3) crossc11_18_4)

theorem crossc11_19_0 : ∀ j, 20 ≤ j → j < 31 → crossP11 19 j = true :=
  range_of_all (lo := 20) (len := 11) (P := crossP11 19) (by decide +kernel)

theorem crossc11_19_1 : ∀ j, 31 ≤ j → j < 32 → crossP11 19 j = true :=
  range_of_all (lo := 31) (len := 1) (P := crossP11 19) (by decide +kernel)

end Erdos634.Draft.Wk73
