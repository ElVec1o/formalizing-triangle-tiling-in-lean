import Erdos634.Draft.Wk73S1218

/-!
# Wk73S1219: cross conditions of the separating edges, rows for `n = 12`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc12_70_0 : ∀ j, 71 ≤ j → j < 84 → crossP12 70 j = true :=
  range_of_all (lo := 71) (len := 13) (P := crossP12 70) (by decide +kernel)

theorem crossRow12_70 : ∀ j, 71 ≤ j → j < 84 → crossP12 70 j = true := crossc12_70_0

theorem crossc12_71_0 : ∀ j, 72 ≤ j → j < 84 → crossP12 71 j = true :=
  range_of_all (lo := 72) (len := 12) (P := crossP12 71) (by decide +kernel)

theorem crossRow12_71 : ∀ j, 72 ≤ j → j < 84 → crossP12 71 j = true := crossc12_71_0

theorem crossc12_72_0 : ∀ j, 73 ≤ j → j < 84 → crossP12 72 j = true :=
  range_of_all (lo := 73) (len := 11) (P := crossP12 72) (by decide +kernel)

theorem crossRow12_72 : ∀ j, 73 ≤ j → j < 84 → crossP12 72 j = true := crossc12_72_0

theorem crossc12_73_0 : ∀ j, 74 ≤ j → j < 84 → crossP12 73 j = true :=
  range_of_all (lo := 74) (len := 10) (P := crossP12 73) (by decide +kernel)

theorem crossRow12_73 : ∀ j, 74 ≤ j → j < 84 → crossP12 73 j = true := crossc12_73_0

end Erdos634.Draft.Wk73
