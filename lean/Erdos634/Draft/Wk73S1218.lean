import Erdos634.Draft.Wk73S1217

/-!
# Wk73S1218: cross conditions of the separating edges, rows for `n = 12`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc12_66_0 : ∀ j, 67 ≤ j → j < 84 → crossP12 66 j = true :=
  range_of_all (lo := 67) (len := 17) (P := crossP12 66) (by decide +kernel)

theorem crossRow12_66 : ∀ j, 67 ≤ j → j < 84 → crossP12 66 j = true := crossc12_66_0

theorem crossc12_67_0 : ∀ j, 68 ≤ j → j < 84 → crossP12 67 j = true :=
  range_of_all (lo := 68) (len := 16) (P := crossP12 67) (by decide +kernel)

theorem crossRow12_67 : ∀ j, 68 ≤ j → j < 84 → crossP12 67 j = true := crossc12_67_0

theorem crossc12_68_0 : ∀ j, 69 ≤ j → j < 84 → crossP12 68 j = true :=
  range_of_all (lo := 69) (len := 15) (P := crossP12 68) (by decide +kernel)

theorem crossRow12_68 : ∀ j, 69 ≤ j → j < 84 → crossP12 68 j = true := crossc12_68_0

theorem crossc12_69_0 : ∀ j, 70 ≤ j → j < 84 → crossP12 69 j = true :=
  range_of_all (lo := 70) (len := 14) (P := crossP12 69) (by decide +kernel)

theorem crossRow12_69 : ∀ j, 70 ≤ j → j < 84 → crossP12 69 j = true := crossc12_69_0

end Erdos634.Draft.Wk73
