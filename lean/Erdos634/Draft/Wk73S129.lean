import Erdos634.Draft.Wk73S128

/-!
# Wk73S129: cross conditions of the separating edges, rows for `n = 12`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc12_30_0 : ∀ j, 31 ≤ j → j < 84 → crossP12 30 j = true :=
  range_of_all (lo := 31) (len := 53) (P := crossP12 30) (by decide +kernel)

theorem crossRow12_30 : ∀ j, 31 ≤ j → j < 84 → crossP12 30 j = true := crossc12_30_0

theorem crossc12_31_0 : ∀ j, 32 ≤ j → j < 84 → crossP12 31 j = true :=
  range_of_all (lo := 32) (len := 52) (P := crossP12 31) (by decide +kernel)

theorem crossRow12_31 : ∀ j, 32 ≤ j → j < 84 → crossP12 31 j = true := crossc12_31_0

theorem crossc12_32_0 : ∀ j, 33 ≤ j → j < 84 → crossP12 32 j = true :=
  range_of_all (lo := 33) (len := 51) (P := crossP12 32) (by decide +kernel)

theorem crossRow12_32 : ∀ j, 33 ≤ j → j < 84 → crossP12 32 j = true := crossc12_32_0

theorem crossc12_33_0 : ∀ j, 34 ≤ j → j < 84 → crossP12 33 j = true :=
  range_of_all (lo := 34) (len := 50) (P := crossP12 33) (by decide +kernel)

theorem crossRow12_33 : ∀ j, 34 ≤ j → j < 84 → crossP12 33 j = true := crossc12_33_0

end Erdos634.Draft.Wk73
