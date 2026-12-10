import Erdos634.Draft.Wk73S124

/-!
# Wk73S125: cross conditions of the separating edges, rows for `n = 12`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc12_14_0 : ∀ j, 15 ≤ j → j < 84 → crossP12 14 j = true :=
  range_of_all (lo := 15) (len := 69) (P := crossP12 14) (by decide +kernel)

theorem crossRow12_14 : ∀ j, 15 ≤ j → j < 84 → crossP12 14 j = true := crossc12_14_0

theorem crossc12_15_0 : ∀ j, 16 ≤ j → j < 84 → crossP12 15 j = true :=
  range_of_all (lo := 16) (len := 68) (P := crossP12 15) (by decide +kernel)

theorem crossRow12_15 : ∀ j, 16 ≤ j → j < 84 → crossP12 15 j = true := crossc12_15_0

theorem crossc12_16_0 : ∀ j, 17 ≤ j → j < 84 → crossP12 16 j = true :=
  range_of_all (lo := 17) (len := 67) (P := crossP12 16) (by decide +kernel)

theorem crossRow12_16 : ∀ j, 17 ≤ j → j < 84 → crossP12 16 j = true := crossc12_16_0

theorem crossc12_17_0 : ∀ j, 18 ≤ j → j < 84 → crossP12 17 j = true :=
  range_of_all (lo := 18) (len := 66) (P := crossP12 17) (by decide +kernel)

theorem crossRow12_17 : ∀ j, 18 ≤ j → j < 84 → crossP12 17 j = true := crossc12_17_0

end Erdos634.Draft.Wk73
