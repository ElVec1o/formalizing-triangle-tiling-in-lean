import Erdos634.Draft.Wk73S1210

/-!
# Wk73S1211: cross conditions of the separating edges, rows for `n = 12`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc12_38_0 : ∀ j, 39 ≤ j → j < 84 → crossP12 38 j = true :=
  range_of_all (lo := 39) (len := 45) (P := crossP12 38) (by decide +kernel)

theorem crossRow12_38 : ∀ j, 39 ≤ j → j < 84 → crossP12 38 j = true := crossc12_38_0

theorem crossc12_39_0 : ∀ j, 40 ≤ j → j < 84 → crossP12 39 j = true :=
  range_of_all (lo := 40) (len := 44) (P := crossP12 39) (by decide +kernel)

theorem crossRow12_39 : ∀ j, 40 ≤ j → j < 84 → crossP12 39 j = true := crossc12_39_0

theorem crossc12_40_0 : ∀ j, 41 ≤ j → j < 84 → crossP12 40 j = true :=
  range_of_all (lo := 41) (len := 43) (P := crossP12 40) (by decide +kernel)

theorem crossRow12_40 : ∀ j, 41 ≤ j → j < 84 → crossP12 40 j = true := crossc12_40_0

theorem crossc12_41_0 : ∀ j, 42 ≤ j → j < 84 → crossP12 41 j = true :=
  range_of_all (lo := 42) (len := 42) (P := crossP12 41) (by decide +kernel)

theorem crossRow12_41 : ∀ j, 42 ≤ j → j < 84 → crossP12 41 j = true := crossc12_41_0

end Erdos634.Draft.Wk73
