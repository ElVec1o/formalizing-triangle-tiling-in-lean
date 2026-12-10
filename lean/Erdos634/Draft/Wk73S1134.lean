import Erdos634.Draft.Wk73S1133

/-!
# Wk73S1134: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_20_1 : ∀ j, 32 ≤ j → j < 33 → crossP11 20 j = true :=
  range_of_all (lo := 32) (len := 1) (P := crossP11 20) (by decide +kernel)

theorem crossc11_20_2 : ∀ j, 33 ≤ j → j < 37 → crossP11 20 j = true :=
  range_of_all (lo := 33) (len := 4) (P := crossP11 20) (by decide +kernel)

theorem crossc11_20_3 : ∀ j, 37 ≤ j → j < 57 → crossP11 20 j = true :=
  range_of_all (lo := 37) (len := 20) (P := crossP11 20) (by decide +kernel)

theorem crossc11_20_4 : ∀ j, 57 ≤ j → j < 66 → crossP11 20 j = true :=
  range_of_all (lo := 57) (len := 9) (P := crossP11 20) (by decide +kernel)

theorem crossRow11_20 : ∀ j, 21 ≤ j → j < 66 → crossP11 20 j = true := (union_range (union_range (union_range (union_range crossc11_20_0 crossc11_20_1) crossc11_20_2) crossc11_20_3) crossc11_20_4)

end Erdos634.Draft.Wk73
