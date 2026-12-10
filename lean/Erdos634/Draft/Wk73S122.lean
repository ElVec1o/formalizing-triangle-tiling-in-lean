import Erdos634.Draft.Wk73S121

/-!
# Wk73S122: cross conditions of the separating edges, rows for `n = 12`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc12_4_0 : ∀ j, 5 ≤ j → j < 55 → crossP12 4 j = true :=
  range_of_all (lo := 5) (len := 50) (P := crossP12 4) (by decide +kernel)

theorem crossc12_4_1 : ∀ j, 55 ≤ j → j < 84 → crossP12 4 j = true :=
  range_of_all (lo := 55) (len := 29) (P := crossP12 4) (by decide +kernel)

theorem crossRow12_4 : ∀ j, 5 ≤ j → j < 84 → crossP12 4 j = true := (union_range crossc12_4_0 crossc12_4_1)

theorem crossc12_5_0 : ∀ j, 6 ≤ j → j < 66 → crossP12 5 j = true :=
  range_of_all (lo := 6) (len := 60) (P := crossP12 5) (by decide +kernel)

theorem crossc12_5_1 : ∀ j, 66 ≤ j → j < 84 → crossP12 5 j = true :=
  range_of_all (lo := 66) (len := 18) (P := crossP12 5) (by decide +kernel)

theorem crossRow12_5 : ∀ j, 6 ≤ j → j < 84 → crossP12 5 j = true := (union_range crossc12_5_0 crossc12_5_1)

end Erdos634.Draft.Wk73
