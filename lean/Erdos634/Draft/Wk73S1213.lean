import Erdos634.Draft.Wk73S1212

/-!
# Wk73S1213: cross conditions of the separating edges, rows for `n = 12`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc12_46_0 : ∀ j, 47 ≤ j → j < 84 → crossP12 46 j = true :=
  range_of_all (lo := 47) (len := 37) (P := crossP12 46) (by decide +kernel)

theorem crossRow12_46 : ∀ j, 47 ≤ j → j < 84 → crossP12 46 j = true := crossc12_46_0

theorem crossc12_47_0 : ∀ j, 48 ≤ j → j < 84 → crossP12 47 j = true :=
  range_of_all (lo := 48) (len := 36) (P := crossP12 47) (by decide +kernel)

theorem crossRow12_47 : ∀ j, 48 ≤ j → j < 84 → crossP12 47 j = true := crossc12_47_0

theorem crossc12_48_0 : ∀ j, 49 ≤ j → j < 84 → crossP12 48 j = true :=
  range_of_all (lo := 49) (len := 35) (P := crossP12 48) (by decide +kernel)

theorem crossRow12_48 : ∀ j, 49 ≤ j → j < 84 → crossP12 48 j = true := crossc12_48_0

theorem crossc12_49_0 : ∀ j, 50 ≤ j → j < 84 → crossP12 49 j = true :=
  range_of_all (lo := 50) (len := 34) (P := crossP12 49) (by decide +kernel)

theorem crossRow12_49 : ∀ j, 50 ≤ j → j < 84 → crossP12 49 j = true := crossc12_49_0

end Erdos634.Draft.Wk73
