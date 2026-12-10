import Erdos634.Draft.Wk73S1113

/-!
# Wk73S1114: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_6_1 : ∀ j, 8 ≤ j → j < 10 → crossP11 6 j = true :=
  range_of_all (lo := 8) (len := 2) (P := crossP11 6) (by decide +kernel)

theorem crossc11_6_2 : ∀ j, 10 ≤ j → j < 20 → crossP11 6 j = true :=
  range_of_all (lo := 10) (len := 10) (P := crossP11 6) (by decide +kernel)

theorem crossc11_6_3 : ∀ j, 20 ≤ j → j < 21 → crossP11 6 j = true :=
  range_of_all (lo := 20) (len := 1) (P := crossP11 6) (by decide +kernel)

theorem crossc11_6_4 : ∀ j, 21 ≤ j → j < 22 → crossP11 6 j = true :=
  range_of_all (lo := 21) (len := 1) (P := crossP11 6) (by decide +kernel)

end Erdos634.Draft.Wk73
