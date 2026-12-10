import Erdos634.Draft.Wk73S1130

/-!
# Wk73S1131: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_17_4 : ∀ j, 54 ≤ j → j < 66 → crossP11 17 j = true :=
  range_of_all (lo := 54) (len := 12) (P := crossP11 17) (by decide +kernel)

theorem crossRow11_17 : ∀ j, 18 ≤ j → j < 66 → crossP11 17 j = true := (union_range (union_range (union_range (union_range crossc11_17_0 crossc11_17_1) crossc11_17_2) crossc11_17_3) crossc11_17_4)

theorem crossc11_18_0 : ∀ j, 19 ≤ j → j < 30 → crossP11 18 j = true :=
  range_of_all (lo := 19) (len := 11) (P := crossP11 18) (by decide +kernel)

theorem crossc11_18_1 : ∀ j, 30 ≤ j → j < 31 → crossP11 18 j = true :=
  range_of_all (lo := 30) (len := 1) (P := crossP11 18) (by decide +kernel)

theorem crossc11_18_2 : ∀ j, 31 ≤ j → j < 35 → crossP11 18 j = true :=
  range_of_all (lo := 31) (len := 4) (P := crossP11 18) (by decide +kernel)

end Erdos634.Draft.Wk73
