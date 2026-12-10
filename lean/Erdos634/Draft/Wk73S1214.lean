import Erdos634.Draft.Wk73S1213

/-!
# Wk73S1214: cross conditions of the separating edges, rows for `n = 12`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc12_50_0 : ∀ j, 51 ≤ j → j < 84 → crossP12 50 j = true :=
  range_of_all (lo := 51) (len := 33) (P := crossP12 50) (by decide +kernel)

theorem crossRow12_50 : ∀ j, 51 ≤ j → j < 84 → crossP12 50 j = true := crossc12_50_0

theorem crossc12_51_0 : ∀ j, 52 ≤ j → j < 84 → crossP12 51 j = true :=
  range_of_all (lo := 52) (len := 32) (P := crossP12 51) (by decide +kernel)

theorem crossRow12_51 : ∀ j, 52 ≤ j → j < 84 → crossP12 51 j = true := crossc12_51_0

theorem crossc12_52_0 : ∀ j, 53 ≤ j → j < 84 → crossP12 52 j = true :=
  range_of_all (lo := 53) (len := 31) (P := crossP12 52) (by decide +kernel)

theorem crossRow12_52 : ∀ j, 53 ≤ j → j < 84 → crossP12 52 j = true := crossc12_52_0

theorem crossc12_53_0 : ∀ j, 54 ≤ j → j < 84 → crossP12 53 j = true :=
  range_of_all (lo := 54) (len := 30) (P := crossP12 53) (by decide +kernel)

theorem crossRow12_53 : ∀ j, 54 ≤ j → j < 84 → crossP12 53 j = true := crossc12_53_0

end Erdos634.Draft.Wk73
