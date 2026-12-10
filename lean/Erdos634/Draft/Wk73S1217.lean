import Erdos634.Draft.Wk73S1216

/-!
# Wk73S1217: cross conditions of the separating edges, rows for `n = 12`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc12_62_0 : ∀ j, 63 ≤ j → j < 84 → crossP12 62 j = true :=
  range_of_all (lo := 63) (len := 21) (P := crossP12 62) (by decide +kernel)

theorem crossRow12_62 : ∀ j, 63 ≤ j → j < 84 → crossP12 62 j = true := crossc12_62_0

theorem crossc12_63_0 : ∀ j, 64 ≤ j → j < 84 → crossP12 63 j = true :=
  range_of_all (lo := 64) (len := 20) (P := crossP12 63) (by decide +kernel)

theorem crossRow12_63 : ∀ j, 64 ≤ j → j < 84 → crossP12 63 j = true := crossc12_63_0

theorem crossc12_64_0 : ∀ j, 65 ≤ j → j < 84 → crossP12 64 j = true :=
  range_of_all (lo := 65) (len := 19) (P := crossP12 64) (by decide +kernel)

theorem crossRow12_64 : ∀ j, 65 ≤ j → j < 84 → crossP12 64 j = true := crossc12_64_0

theorem crossc12_65_0 : ∀ j, 66 ≤ j → j < 84 → crossP12 65 j = true :=
  range_of_all (lo := 66) (len := 18) (P := crossP12 65) (by decide +kernel)

theorem crossRow12_65 : ∀ j, 66 ≤ j → j < 84 → crossP12 65 j = true := crossc12_65_0

end Erdos634.Draft.Wk73
