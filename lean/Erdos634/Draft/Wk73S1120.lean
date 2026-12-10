import Erdos634.Draft.Wk73S1119

/-!
# Wk73S1120: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_9_2 : ∀ j, 13 ≤ j → j < 14 → crossP11 9 j = true :=
  range_of_all (lo := 13) (len := 1) (P := crossP11 9) (by decide +kernel)

theorem crossc11_9_3 : ∀ j, 14 ≤ j → j < 25 → crossP11 9 j = true :=
  range_of_all (lo := 14) (len := 11) (P := crossP11 9) (by decide +kernel)

theorem crossc11_9_4 : ∀ j, 25 ≤ j → j < 45 → crossP11 9 j = true :=
  range_of_all (lo := 25) (len := 20) (P := crossP11 9) (by decide +kernel)

theorem crossc11_9_5 : ∀ j, 45 ≤ j → j < 65 → crossP11 9 j = true :=
  range_of_all (lo := 45) (len := 20) (P := crossP11 9) (by decide +kernel)

end Erdos634.Draft.Wk73
