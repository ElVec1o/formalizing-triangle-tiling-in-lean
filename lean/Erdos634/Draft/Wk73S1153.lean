import Erdos634.Draft.Wk73S1152

/-!
# Wk73S1153: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_38_2 : ∀ j, 55 ≤ j → j < 61 → crossP11 38 j = true :=
  range_of_all (lo := 55) (len := 6) (P := crossP11 38) (by decide +kernel)

theorem crossc11_38_3 : ∀ j, 61 ≤ j → j < 66 → crossP11 38 j = true :=
  range_of_all (lo := 61) (len := 5) (P := crossP11 38) (by decide +kernel)

theorem crossRow11_38 : ∀ j, 39 ≤ j → j < 66 → crossP11 38 j = true := (union_range (union_range (union_range crossc11_38_0 crossc11_38_1) crossc11_38_2) crossc11_38_3)

theorem crossc11_39_0 : ∀ j, 40 ≤ j → j < 45 → crossP11 39 j = true :=
  range_of_all (lo := 40) (len := 5) (P := crossP11 39) (by decide +kernel)

theorem crossc11_39_1 : ∀ j, 45 ≤ j → j < 46 → crossP11 39 j = true :=
  range_of_all (lo := 45) (len := 1) (P := crossP11 39) (by decide +kernel)

end Erdos634.Draft.Wk73
