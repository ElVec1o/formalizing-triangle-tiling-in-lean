import Erdos634.Draft.Wk73S129

/-!
# Wk73S1210: cross conditions of the separating edges, rows for `n = 12`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc12_34_0 : ∀ j, 35 ≤ j → j < 84 → crossP12 34 j = true :=
  range_of_all (lo := 35) (len := 49) (P := crossP12 34) (by decide +kernel)

theorem crossRow12_34 : ∀ j, 35 ≤ j → j < 84 → crossP12 34 j = true := crossc12_34_0

theorem crossc12_35_0 : ∀ j, 36 ≤ j → j < 84 → crossP12 35 j = true :=
  range_of_all (lo := 36) (len := 48) (P := crossP12 35) (by decide +kernel)

theorem crossRow12_35 : ∀ j, 36 ≤ j → j < 84 → crossP12 35 j = true := crossc12_35_0

theorem crossc12_36_0 : ∀ j, 37 ≤ j → j < 84 → crossP12 36 j = true :=
  range_of_all (lo := 37) (len := 47) (P := crossP12 36) (by decide +kernel)

theorem crossRow12_36 : ∀ j, 37 ≤ j → j < 84 → crossP12 36 j = true := crossc12_36_0

theorem crossc12_37_0 : ∀ j, 38 ≤ j → j < 84 → crossP12 37 j = true :=
  range_of_all (lo := 38) (len := 46) (P := crossP12 37) (by decide +kernel)

theorem crossRow12_37 : ∀ j, 38 ≤ j → j < 84 → crossP12 37 j = true := crossc12_37_0

end Erdos634.Draft.Wk73
