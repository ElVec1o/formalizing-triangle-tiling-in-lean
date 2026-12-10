import Erdos634.Draft.Wk73S117

/-!
# Wk73S118: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_3_2 : ∀ j, 7 ≤ j → j < 9 → crossP11 3 j = true :=
  range_of_all (lo := 7) (len := 2) (P := crossP11 3) (by decide +kernel)

theorem crossc11_3_3 : ∀ j, 9 ≤ j → j < 11 → crossP11 3 j = true :=
  range_of_all (lo := 9) (len := 2) (P := crossP11 3) (by decide +kernel)

theorem crossc11_3_4 : ∀ j, 11 ≤ j → j < 18 → crossP11 3 j = true :=
  range_of_all (lo := 11) (len := 7) (P := crossP11 3) (by decide +kernel)

theorem crossc11_3_5 : ∀ j, 18 ≤ j → j < 19 → crossP11 3 j = true :=
  range_of_all (lo := 18) (len := 1) (P := crossP11 3) (by decide +kernel)

end Erdos634.Draft.Wk73
