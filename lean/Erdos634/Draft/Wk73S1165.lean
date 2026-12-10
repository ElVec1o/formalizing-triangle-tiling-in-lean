import Erdos634.Draft.Wk73S1164

/-!
# Wk73S1165: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_53_2 : ∀ j, 60 ≤ j → j < 66 → crossP11 53 j = true :=
  range_of_all (lo := 60) (len := 6) (P := crossP11 53) (by decide +kernel)

theorem crossRow11_53 : ∀ j, 54 ≤ j → j < 66 → crossP11 53 j = true := (union_range (union_range crossc11_53_0 crossc11_53_1) crossc11_53_2)

theorem crossc11_54_0 : ∀ j, 55 ≤ j → j < 60 → crossP11 54 j = true :=
  range_of_all (lo := 55) (len := 5) (P := crossP11 54) (by decide +kernel)

theorem crossc11_54_1 : ∀ j, 60 ≤ j → j < 61 → crossP11 54 j = true :=
  range_of_all (lo := 60) (len := 1) (P := crossP11 54) (by decide +kernel)

theorem crossc11_54_2 : ∀ j, 61 ≤ j → j < 66 → crossP11 54 j = true :=
  range_of_all (lo := 61) (len := 5) (P := crossP11 54) (by decide +kernel)

theorem crossRow11_54 : ∀ j, 55 ≤ j → j < 66 → crossP11 54 j = true := (union_range (union_range crossc11_54_0 crossc11_54_1) crossc11_54_2)

end Erdos634.Draft.Wk73
