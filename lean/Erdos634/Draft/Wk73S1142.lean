import Erdos634.Draft.Wk73S1141

/-!
# Wk73S1142: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_27_2 : ∀ j, 44 ≤ j → j < 49 → crossP11 27 j = true :=
  range_of_all (lo := 44) (len := 5) (P := crossP11 27) (by decide +kernel)

theorem crossc11_27_3 : ∀ j, 49 ≤ j → j < 66 → crossP11 27 j = true :=
  range_of_all (lo := 49) (len := 17) (P := crossP11 27) (by decide +kernel)

theorem crossRow11_27 : ∀ j, 28 ≤ j → j < 66 → crossP11 27 j = true := (union_range (union_range (union_range crossc11_27_0 crossc11_27_1) crossc11_27_2) crossc11_27_3)

theorem crossc11_28_0 : ∀ j, 29 ≤ j → j < 34 → crossP11 28 j = true :=
  range_of_all (lo := 29) (len := 5) (P := crossP11 28) (by decide +kernel)

theorem crossc11_28_1 : ∀ j, 34 ≤ j → j < 44 → crossP11 28 j = true :=
  range_of_all (lo := 34) (len := 10) (P := crossP11 28) (by decide +kernel)

end Erdos634.Draft.Wk73
