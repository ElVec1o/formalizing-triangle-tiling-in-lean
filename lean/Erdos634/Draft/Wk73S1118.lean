import Erdos634.Draft.Wk73S1117

/-!
# Wk73S1118: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_8_1 : ∀ j, 10 ≤ j → j < 12 → crossP11 8 j = true :=
  range_of_all (lo := 10) (len := 2) (P := crossP11 8) (by decide +kernel)

theorem crossc11_8_2 : ∀ j, 12 ≤ j → j < 13 → crossP11 8 j = true :=
  range_of_all (lo := 12) (len := 1) (P := crossP11 8) (by decide +kernel)

theorem crossc11_8_3 : ∀ j, 13 ≤ j → j < 24 → crossP11 8 j = true :=
  range_of_all (lo := 13) (len := 11) (P := crossP11 8) (by decide +kernel)

theorem crossc11_8_4 : ∀ j, 24 ≤ j → j < 44 → crossP11 8 j = true :=
  range_of_all (lo := 24) (len := 20) (P := crossP11 8) (by decide +kernel)

end Erdos634.Draft.Wk73
