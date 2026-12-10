import Erdos634.Draft.Wk73S126

/-!
# Wk73S127: cross conditions of the separating edges, rows for `n = 12`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc12_22_0 : ∀ j, 23 ≤ j → j < 84 → crossP12 22 j = true :=
  range_of_all (lo := 23) (len := 61) (P := crossP12 22) (by decide +kernel)

theorem crossRow12_22 : ∀ j, 23 ≤ j → j < 84 → crossP12 22 j = true := crossc12_22_0

theorem crossc12_23_0 : ∀ j, 24 ≤ j → j < 84 → crossP12 23 j = true :=
  range_of_all (lo := 24) (len := 60) (P := crossP12 23) (by decide +kernel)

theorem crossRow12_23 : ∀ j, 24 ≤ j → j < 84 → crossP12 23 j = true := crossc12_23_0

theorem crossc12_24_0 : ∀ j, 25 ≤ j → j < 84 → crossP12 24 j = true :=
  range_of_all (lo := 25) (len := 59) (P := crossP12 24) (by decide +kernel)

theorem crossRow12_24 : ∀ j, 25 ≤ j → j < 84 → crossP12 24 j = true := crossc12_24_0

theorem crossc12_25_0 : ∀ j, 26 ≤ j → j < 84 → crossP12 25 j = true :=
  range_of_all (lo := 26) (len := 58) (P := crossP12 25) (by decide +kernel)

theorem crossRow12_25 : ∀ j, 26 ≤ j → j < 84 → crossP12 25 j = true := crossc12_25_0

end Erdos634.Draft.Wk73
