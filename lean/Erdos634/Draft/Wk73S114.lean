import Erdos634.Draft.Wk73S113

/-!
# Wk73S114: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_1_5 : ∀ j, 11 ≤ j → j < 16 → crossP11 1 j = true :=
  range_of_all (lo := 11) (len := 5) (P := crossP11 1) (by decide +kernel)

theorem crossc11_1_6 : ∀ j, 16 ≤ j → j < 17 → crossP11 1 j = true :=
  range_of_all (lo := 16) (len := 1) (P := crossP11 1) (by decide +kernel)

theorem crossc11_1_7 : ∀ j, 17 ≤ j → j < 28 → crossP11 1 j = true :=
  range_of_all (lo := 17) (len := 11) (P := crossP11 1) (by decide +kernel)

theorem crossc11_1_8 : ∀ j, 28 ≤ j → j < 48 → crossP11 1 j = true :=
  range_of_all (lo := 28) (len := 20) (P := crossP11 1) (by decide +kernel)

end Erdos634.Draft.Wk73
