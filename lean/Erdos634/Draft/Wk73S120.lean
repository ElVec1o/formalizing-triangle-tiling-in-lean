import Erdos634.Draft.Wk73P12k

/-!
# Wk73S120: cross conditions of the separating edges, rows for `n = 12`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc12_0_0 : ∀ j, 1 ≤ j → j < 21 → crossP12 0 j = true :=
  range_of_all (lo := 1) (len := 20) (P := crossP12 0) (by decide +kernel)

theorem crossc12_0_1 : ∀ j, 21 ≤ j → j < 84 → crossP12 0 j = true :=
  range_of_all (lo := 21) (len := 63) (P := crossP12 0) (by decide +kernel)

theorem crossRow12_0 : ∀ j, 1 ≤ j → j < 84 → crossP12 0 j = true := (union_range crossc12_0_0 crossc12_0_1)

theorem crossc12_1_0 : ∀ j, 2 ≤ j → j < 32 → crossP12 1 j = true :=
  range_of_all (lo := 2) (len := 30) (P := crossP12 1) (by decide +kernel)

theorem crossc12_1_1 : ∀ j, 32 ≤ j → j < 84 → crossP12 1 j = true :=
  range_of_all (lo := 32) (len := 52) (P := crossP12 1) (by decide +kernel)

theorem crossRow12_1 : ∀ j, 2 ≤ j → j < 84 → crossP12 1 j = true := (union_range crossc12_1_0 crossc12_1_1)

end Erdos634.Draft.Wk73
