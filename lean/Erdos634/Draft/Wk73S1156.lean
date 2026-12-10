import Erdos634.Draft.Wk73S1155

/-!
# Wk73S1156: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_41_2 : ∀ j, 48 ≤ j → j < 64 → crossP11 41 j = true :=
  range_of_all (lo := 48) (len := 16) (P := crossP11 41) (by decide +kernel)

theorem crossc11_41_3 : ∀ j, 64 ≤ j → j < 66 → crossP11 41 j = true :=
  range_of_all (lo := 64) (len := 2) (P := crossP11 41) (by decide +kernel)

theorem crossRow11_41 : ∀ j, 42 ≤ j → j < 66 → crossP11 41 j = true := (union_range (union_range (union_range crossc11_41_0 crossc11_41_1) crossc11_41_2) crossc11_41_3)

theorem crossc11_42_0 : ∀ j, 43 ≤ j → j < 48 → crossP11 42 j = true :=
  range_of_all (lo := 43) (len := 5) (P := crossP11 42) (by decide +kernel)

theorem crossc11_42_1 : ∀ j, 48 ≤ j → j < 49 → crossP11 42 j = true :=
  range_of_all (lo := 48) (len := 1) (P := crossP11 42) (by decide +kernel)

end Erdos634.Draft.Wk73
