import Erdos634.Draft.Wk73S1153

/-!
# Wk73S1154: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_39_2 : ∀ j, 46 ≤ j → j < 62 → crossP11 39 j = true :=
  range_of_all (lo := 46) (len := 16) (P := crossP11 39) (by decide +kernel)

theorem crossc11_39_3 : ∀ j, 62 ≤ j → j < 66 → crossP11 39 j = true :=
  range_of_all (lo := 62) (len := 4) (P := crossP11 39) (by decide +kernel)

theorem crossRow11_39 : ∀ j, 40 ≤ j → j < 66 → crossP11 39 j = true := (union_range (union_range (union_range crossc11_39_0 crossc11_39_1) crossc11_39_2) crossc11_39_3)

theorem crossc11_40_0 : ∀ j, 41 ≤ j → j < 46 → crossP11 40 j = true :=
  range_of_all (lo := 41) (len := 5) (P := crossP11 40) (by decide +kernel)

theorem crossc11_40_1 : ∀ j, 46 ≤ j → j < 47 → crossP11 40 j = true :=
  range_of_all (lo := 46) (len := 1) (P := crossP11 40) (by decide +kernel)

end Erdos634.Draft.Wk73
