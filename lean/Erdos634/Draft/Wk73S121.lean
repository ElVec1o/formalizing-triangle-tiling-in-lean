import Erdos634.Draft.Wk73S120

/-!
# Wk73S121: cross conditions of the separating edges, rows for `n = 12`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc12_2_0 : ∀ j, 3 ≤ j → j < 33 → crossP12 2 j = true :=
  range_of_all (lo := 3) (len := 30) (P := crossP12 2) (by decide +kernel)

theorem crossc12_2_1 : ∀ j, 33 ≤ j → j < 84 → crossP12 2 j = true :=
  range_of_all (lo := 33) (len := 51) (P := crossP12 2) (by decide +kernel)

theorem crossRow12_2 : ∀ j, 3 ≤ j → j < 84 → crossP12 2 j = true := (union_range crossc12_2_0 crossc12_2_1)

theorem crossc12_3_0 : ∀ j, 4 ≤ j → j < 44 → crossP12 3 j = true :=
  range_of_all (lo := 4) (len := 40) (P := crossP12 3) (by decide +kernel)

theorem crossc12_3_1 : ∀ j, 44 ≤ j → j < 84 → crossP12 3 j = true :=
  range_of_all (lo := 44) (len := 40) (P := crossP12 3) (by decide +kernel)

theorem crossRow12_3 : ∀ j, 4 ≤ j → j < 84 → crossP12 3 j = true := (union_range crossc12_3_0 crossc12_3_1)

end Erdos634.Draft.Wk73
