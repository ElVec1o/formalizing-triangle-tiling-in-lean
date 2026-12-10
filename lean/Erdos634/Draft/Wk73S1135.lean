import Erdos634.Draft.Wk73S1134

/-!
# Wk73S1135: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_21_0 : ∀ j, 22 ≤ j → j < 23 → crossP11 21 j = true :=
  range_of_all (lo := 22) (len := 1) (P := crossP11 21) (by decide +kernel)

theorem crossc11_21_1 : ∀ j, 23 ≤ j → j < 33 → crossP11 21 j = true :=
  range_of_all (lo := 23) (len := 10) (P := crossP11 21) (by decide +kernel)

theorem crossc11_21_2 : ∀ j, 33 ≤ j → j < 38 → crossP11 21 j = true :=
  range_of_all (lo := 33) (len := 5) (P := crossP11 21) (by decide +kernel)

theorem crossc11_21_3 : ∀ j, 38 ≤ j → j < 58 → crossP11 21 j = true :=
  range_of_all (lo := 38) (len := 20) (P := crossP11 21) (by decide +kernel)

end Erdos634.Draft.Wk73
