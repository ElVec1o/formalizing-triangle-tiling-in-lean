import Erdos634.Draft.Wk73S1146

/-!
# Wk73S1147: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_32_2 : ∀ j, 38 ≤ j → j < 54 → crossP11 32 j = true :=
  range_of_all (lo := 38) (len := 16) (P := crossP11 32) (by decide +kernel)

theorem crossc11_32_3 : ∀ j, 54 ≤ j → j < 66 → crossP11 32 j = true :=
  range_of_all (lo := 54) (len := 12) (P := crossP11 32) (by decide +kernel)

theorem crossRow11_32 : ∀ j, 33 ≤ j → j < 66 → crossP11 32 j = true := (union_range (union_range (union_range crossc11_32_0 crossc11_32_1) crossc11_32_2) crossc11_32_3)

theorem crossc11_33_0 : ∀ j, 34 ≤ j → j < 50 → crossP11 33 j = true :=
  range_of_all (lo := 34) (len := 16) (P := crossP11 33) (by decide +kernel)

theorem crossc11_33_1 : ∀ j, 50 ≤ j → j < 51 → crossP11 33 j = true :=
  range_of_all (lo := 50) (len := 1) (P := crossP11 33) (by decide +kernel)

end Erdos634.Draft.Wk73
