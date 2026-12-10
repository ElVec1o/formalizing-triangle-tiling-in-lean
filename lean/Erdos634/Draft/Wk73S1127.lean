import Erdos634.Draft.Wk73S1126

/-!
# Wk73S1127: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_14_3 : ∀ j, 42 ≤ j → j < 62 → crossP11 14 j = true :=
  range_of_all (lo := 42) (len := 20) (P := crossP11 14) (by decide +kernel)

theorem crossc11_14_4 : ∀ j, 62 ≤ j → j < 66 → crossP11 14 j = true :=
  range_of_all (lo := 62) (len := 4) (P := crossP11 14) (by decide +kernel)

theorem crossRow11_14 : ∀ j, 15 ≤ j → j < 66 → crossP11 14 j = true := (union_range (union_range (union_range (union_range crossc11_14_0 crossc11_14_1) crossc11_14_2) crossc11_14_3) crossc11_14_4)

theorem crossc11_15_0 : ∀ j, 16 ≤ j → j < 27 → crossP11 15 j = true :=
  range_of_all (lo := 16) (len := 11) (P := crossP11 15) (by decide +kernel)

theorem crossc11_15_1 : ∀ j, 27 ≤ j → j < 28 → crossP11 15 j = true :=
  range_of_all (lo := 27) (len := 1) (P := crossP11 15) (by decide +kernel)

end Erdos634.Draft.Wk73
