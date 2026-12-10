import Erdos634.Draft.Wk73S1128

/-!
# Wk73S1129: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_16_1 : ∀ j, 28 ≤ j → j < 29 → crossP11 16 j = true :=
  range_of_all (lo := 28) (len := 1) (P := crossP11 16) (by decide +kernel)

theorem crossc11_16_2 : ∀ j, 29 ≤ j → j < 44 → crossP11 16 j = true :=
  range_of_all (lo := 29) (len := 15) (P := crossP11 16) (by decide +kernel)

theorem crossc11_16_3 : ∀ j, 44 ≤ j → j < 64 → crossP11 16 j = true :=
  range_of_all (lo := 44) (len := 20) (P := crossP11 16) (by decide +kernel)

theorem crossc11_16_4 : ∀ j, 64 ≤ j → j < 66 → crossP11 16 j = true :=
  range_of_all (lo := 64) (len := 2) (P := crossP11 16) (by decide +kernel)

theorem crossRow11_16 : ∀ j, 17 ≤ j → j < 66 → crossP11 16 j = true := (union_range (union_range (union_range (union_range crossc11_16_0 crossc11_16_1) crossc11_16_2) crossc11_16_3) crossc11_16_4)

end Erdos634.Draft.Wk73
