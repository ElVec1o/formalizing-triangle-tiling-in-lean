import Erdos634.Draft.Wk73S122

/-!
# Wk73S123: cross conditions of the separating edges, rows for `n = 12`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc12_6_0 : ∀ j, 7 ≤ j → j < 84 → crossP12 6 j = true :=
  range_of_all (lo := 7) (len := 77) (P := crossP12 6) (by decide +kernel)

theorem crossRow12_6 : ∀ j, 7 ≤ j → j < 84 → crossP12 6 j = true := crossc12_6_0

theorem crossc12_7_0 : ∀ j, 8 ≤ j → j < 84 → crossP12 7 j = true :=
  range_of_all (lo := 8) (len := 76) (P := crossP12 7) (by decide +kernel)

theorem crossRow12_7 : ∀ j, 8 ≤ j → j < 84 → crossP12 7 j = true := crossc12_7_0

theorem crossc12_8_0 : ∀ j, 9 ≤ j → j < 84 → crossP12 8 j = true :=
  range_of_all (lo := 9) (len := 75) (P := crossP12 8) (by decide +kernel)

theorem crossRow12_8 : ∀ j, 9 ≤ j → j < 84 → crossP12 8 j = true := crossc12_8_0

theorem crossc12_9_0 : ∀ j, 10 ≤ j → j < 84 → crossP12 9 j = true :=
  range_of_all (lo := 10) (len := 74) (P := crossP12 9) (by decide +kernel)

theorem crossRow12_9 : ∀ j, 10 ≤ j → j < 84 → crossP12 9 j = true := crossc12_9_0

end Erdos634.Draft.Wk73
