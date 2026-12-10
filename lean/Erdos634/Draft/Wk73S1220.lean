import Erdos634.Draft.Wk73S1219

/-!
# Wk73S1220: cross conditions of the separating edges, rows for `n = 12`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc12_74_0 : ∀ j, 75 ≤ j → j < 84 → crossP12 74 j = true :=
  range_of_all (lo := 75) (len := 9) (P := crossP12 74) (by decide +kernel)

theorem crossRow12_74 : ∀ j, 75 ≤ j → j < 84 → crossP12 74 j = true := crossc12_74_0

theorem crossc12_75_0 : ∀ j, 76 ≤ j → j < 84 → crossP12 75 j = true :=
  range_of_all (lo := 76) (len := 8) (P := crossP12 75) (by decide +kernel)

theorem crossRow12_75 : ∀ j, 76 ≤ j → j < 84 → crossP12 75 j = true := crossc12_75_0

theorem crossc12_76_0 : ∀ j, 77 ≤ j → j < 84 → crossP12 76 j = true :=
  range_of_all (lo := 77) (len := 7) (P := crossP12 76) (by decide +kernel)

theorem crossRow12_76 : ∀ j, 77 ≤ j → j < 84 → crossP12 76 j = true := crossc12_76_0

theorem crossc12_77_0 : ∀ j, 78 ≤ j → j < 84 → crossP12 77 j = true :=
  range_of_all (lo := 78) (len := 6) (P := crossP12 77) (by decide +kernel)

theorem crossRow12_77 : ∀ j, 78 ≤ j → j < 84 → crossP12 77 j = true := crossc12_77_0

end Erdos634.Draft.Wk73
