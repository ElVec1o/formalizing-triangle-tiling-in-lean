import Erdos634.Draft.Wk73S1214

/-!
# Wk73S1215: cross conditions of the separating edges, rows for `n = 12`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc12_54_0 : ∀ j, 55 ≤ j → j < 84 → crossP12 54 j = true :=
  range_of_all (lo := 55) (len := 29) (P := crossP12 54) (by decide +kernel)

theorem crossRow12_54 : ∀ j, 55 ≤ j → j < 84 → crossP12 54 j = true := crossc12_54_0

theorem crossc12_55_0 : ∀ j, 56 ≤ j → j < 84 → crossP12 55 j = true :=
  range_of_all (lo := 56) (len := 28) (P := crossP12 55) (by decide +kernel)

theorem crossRow12_55 : ∀ j, 56 ≤ j → j < 84 → crossP12 55 j = true := crossc12_55_0

theorem crossc12_56_0 : ∀ j, 57 ≤ j → j < 84 → crossP12 56 j = true :=
  range_of_all (lo := 57) (len := 27) (P := crossP12 56) (by decide +kernel)

theorem crossRow12_56 : ∀ j, 57 ≤ j → j < 84 → crossP12 56 j = true := crossc12_56_0

theorem crossc12_57_0 : ∀ j, 58 ≤ j → j < 84 → crossP12 57 j = true :=
  range_of_all (lo := 58) (len := 26) (P := crossP12 57) (by decide +kernel)

theorem crossRow12_57 : ∀ j, 58 ≤ j → j < 84 → crossP12 57 j = true := crossc12_57_0

end Erdos634.Draft.Wk73
