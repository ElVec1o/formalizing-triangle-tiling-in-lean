import Erdos634.Draft.Wk73S1149

/-!
# Wk73S1150: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_35_2 : ∀ j, 53 ≤ j → j < 58 → crossP11 35 j = true :=
  range_of_all (lo := 53) (len := 5) (P := crossP11 35) (by decide +kernel)

theorem crossc11_35_3 : ∀ j, 58 ≤ j → j < 66 → crossP11 35 j = true :=
  range_of_all (lo := 58) (len := 8) (P := crossP11 35) (by decide +kernel)

theorem crossRow11_35 : ∀ j, 36 ≤ j → j < 66 → crossP11 35 j = true := (union_range (union_range (union_range crossc11_35_0 crossc11_35_1) crossc11_35_2) crossc11_35_3)

theorem crossc11_36_0 : ∀ j, 37 ≤ j → j < 53 → crossP11 36 j = true :=
  range_of_all (lo := 37) (len := 16) (P := crossP11 36) (by decide +kernel)

theorem crossc11_36_1 : ∀ j, 53 ≤ j → j < 54 → crossP11 36 j = true :=
  range_of_all (lo := 53) (len := 1) (P := crossP11 36) (by decide +kernel)

end Erdos634.Draft.Wk73
