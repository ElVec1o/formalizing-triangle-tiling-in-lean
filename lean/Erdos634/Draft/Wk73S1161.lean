import Erdos634.Draft.Wk73S1160

/-!
# Wk73S1161: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_47_2 : ∀ j, 65 ≤ j → j < 66 → crossP11 47 j = true :=
  range_of_all (lo := 65) (len := 1) (P := crossP11 47) (by decide +kernel)

theorem crossRow11_47 : ∀ j, 48 ≤ j → j < 66 → crossP11 47 j = true := (union_range (union_range crossc11_47_0 crossc11_47_1) crossc11_47_2)

theorem crossc11_48_0 : ∀ j, 49 ≤ j → j < 65 → crossP11 48 j = true :=
  range_of_all (lo := 49) (len := 16) (P := crossP11 48) (by decide +kernel)

theorem crossc11_48_1 : ∀ j, 65 ≤ j → j < 66 → crossP11 48 j = true :=
  range_of_all (lo := 65) (len := 1) (P := crossP11 48) (by decide +kernel)

theorem crossRow11_48 : ∀ j, 49 ≤ j → j < 66 → crossP11 48 j = true := (union_range crossc11_48_0 crossc11_48_1)

theorem crossc11_49_0 : ∀ j, 50 ≤ j → j < 56 → crossP11 49 j = true :=
  range_of_all (lo := 50) (len := 6) (P := crossP11 49) (by decide +kernel)

end Erdos634.Draft.Wk73
