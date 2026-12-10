import Erdos634.Draft.Wk73S1122

/-!
# Wk73S1123: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_11_2 : ∀ j, 24 ≤ j → j < 39 → crossP11 11 j = true :=
  range_of_all (lo := 24) (len := 15) (P := crossP11 11) (by decide +kernel)

theorem crossc11_11_3 : ∀ j, 39 ≤ j → j < 59 → crossP11 11 j = true :=
  range_of_all (lo := 39) (len := 20) (P := crossP11 11) (by decide +kernel)

theorem crossc11_11_4 : ∀ j, 59 ≤ j → j < 66 → crossP11 11 j = true :=
  range_of_all (lo := 59) (len := 7) (P := crossP11 11) (by decide +kernel)

theorem crossRow11_11 : ∀ j, 12 ≤ j → j < 66 → crossP11 11 j = true := (union_range (union_range (union_range (union_range crossc11_11_0 crossc11_11_1) crossc11_11_2) crossc11_11_3) crossc11_11_4)

theorem crossc11_12_0 : ∀ j, 13 ≤ j → j < 24 → crossP11 12 j = true :=
  range_of_all (lo := 13) (len := 11) (P := crossP11 12) (by decide +kernel)

end Erdos634.Draft.Wk73
