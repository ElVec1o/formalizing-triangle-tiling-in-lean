import Erdos634.Draft.Wk73P11_43

/-!
# Wk73S110: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_0_0 : ∀ j, 1 ≤ j → j < 2 → crossP11 0 j = true :=
  range_of_all (lo := 1) (len := 1) (P := crossP11 0) (by decide +kernel)

theorem crossc11_0_1 : ∀ j, 2 ≤ j → j < 4 → crossP11 0 j = true :=
  range_of_all (lo := 2) (len := 2) (P := crossP11 0) (by decide +kernel)

theorem crossc11_0_2 : ∀ j, 4 ≤ j → j < 6 → crossP11 0 j = true :=
  range_of_all (lo := 4) (len := 2) (P := crossP11 0) (by decide +kernel)

theorem crossc11_0_3 : ∀ j, 6 ≤ j → j < 8 → crossP11 0 j = true :=
  range_of_all (lo := 6) (len := 2) (P := crossP11 0) (by decide +kernel)

end Erdos634.Draft.Wk73
