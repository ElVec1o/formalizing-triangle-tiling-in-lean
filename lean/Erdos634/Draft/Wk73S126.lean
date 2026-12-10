import Erdos634.Draft.Wk73S125

/-!
# Wk73S126: cross conditions of the separating edges, rows for `n = 12`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc12_18_0 : ∀ j, 19 ≤ j → j < 84 → crossP12 18 j = true :=
  range_of_all (lo := 19) (len := 65) (P := crossP12 18) (by decide +kernel)

theorem crossRow12_18 : ∀ j, 19 ≤ j → j < 84 → crossP12 18 j = true := crossc12_18_0

theorem crossc12_19_0 : ∀ j, 20 ≤ j → j < 84 → crossP12 19 j = true :=
  range_of_all (lo := 20) (len := 64) (P := crossP12 19) (by decide +kernel)

theorem crossRow12_19 : ∀ j, 20 ≤ j → j < 84 → crossP12 19 j = true := crossc12_19_0

theorem crossc12_20_0 : ∀ j, 21 ≤ j → j < 84 → crossP12 20 j = true :=
  range_of_all (lo := 21) (len := 63) (P := crossP12 20) (by decide +kernel)

theorem crossRow12_20 : ∀ j, 21 ≤ j → j < 84 → crossP12 20 j = true := crossc12_20_0

theorem crossc12_21_0 : ∀ j, 22 ≤ j → j < 84 → crossP12 21 j = true :=
  range_of_all (lo := 22) (len := 62) (P := crossP12 21) (by decide +kernel)

theorem crossRow12_21 : ∀ j, 22 ≤ j → j < 84 → crossP12 21 j = true := crossc12_21_0

end Erdos634.Draft.Wk73
