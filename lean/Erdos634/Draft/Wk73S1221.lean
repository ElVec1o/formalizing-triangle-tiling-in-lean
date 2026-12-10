import Erdos634.Draft.Wk73S1220

/-!
# Wk73S1221: cross conditions of the separating edges, rows for `n = 12`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc12_78_0 : ∀ j, 79 ≤ j → j < 84 → crossP12 78 j = true :=
  range_of_all (lo := 79) (len := 5) (P := crossP12 78) (by decide +kernel)

theorem crossRow12_78 : ∀ j, 79 ≤ j → j < 84 → crossP12 78 j = true := crossc12_78_0

theorem crossc12_79_0 : ∀ j, 80 ≤ j → j < 84 → crossP12 79 j = true :=
  range_of_all (lo := 80) (len := 4) (P := crossP12 79) (by decide +kernel)

theorem crossRow12_79 : ∀ j, 80 ≤ j → j < 84 → crossP12 79 j = true := crossc12_79_0

theorem crossc12_80_0 : ∀ j, 81 ≤ j → j < 84 → crossP12 80 j = true :=
  range_of_all (lo := 81) (len := 3) (P := crossP12 80) (by decide +kernel)

theorem crossRow12_80 : ∀ j, 81 ≤ j → j < 84 → crossP12 80 j = true := crossc12_80_0

theorem crossc12_81_0 : ∀ j, 82 ≤ j → j < 84 → crossP12 81 j = true :=
  range_of_all (lo := 82) (len := 2) (P := crossP12 81) (by decide +kernel)

theorem crossRow12_81 : ∀ j, 82 ≤ j → j < 84 → crossP12 81 j = true := crossc12_81_0

end Erdos634.Draft.Wk73
