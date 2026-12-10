import Erdos634.Draft.Wk73S111

/-!
# Wk73S112: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_0_8 : ∀ j, 16 ≤ j → j < 27 → crossP11 0 j = true :=
  range_of_all (lo := 16) (len := 11) (P := crossP11 0) (by decide +kernel)

theorem crossc11_0_9 : ∀ j, 27 ≤ j → j < 47 → crossP11 0 j = true :=
  range_of_all (lo := 27) (len := 20) (P := crossP11 0) (by decide +kernel)

theorem crossc11_0_10 : ∀ j, 47 ≤ j → j < 66 → crossP11 0 j = true :=
  range_of_all (lo := 47) (len := 19) (P := crossP11 0) (by decide +kernel)

theorem crossRow11_0 : ∀ j, 1 ≤ j → j < 66 → crossP11 0 j = true := (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range (union_range crossc11_0_0 crossc11_0_1) crossc11_0_2) crossc11_0_3) crossc11_0_4) crossc11_0_5) crossc11_0_6) crossc11_0_7) crossc11_0_8) crossc11_0_9) crossc11_0_10)

theorem crossc11_1_0 : ∀ j, 2 ≤ j → j < 3 → crossP11 1 j = true :=
  range_of_all (lo := 2) (len := 1) (P := crossP11 1) (by decide +kernel)

end Erdos634.Draft.Wk73
