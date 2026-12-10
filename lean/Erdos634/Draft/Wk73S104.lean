import Erdos634.Draft.Wk73S103

/-!
# Wk73S104: cross conditions of the separating edges, rows for `n = 10`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(10, 4)` (50 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc10_14_0 : ∀ j, 15 ≤ j → j < 50 → crossP10 14 j = true :=
  range_of_all (lo := 15) (len := 35) (P := crossP10 14) (by decide +kernel)

theorem crossRow10_14 : ∀ j, 15 ≤ j → j < 50 → crossP10 14 j = true := crossc10_14_0

theorem crossc10_15_0 : ∀ j, 16 ≤ j → j < 50 → crossP10 15 j = true :=
  range_of_all (lo := 16) (len := 34) (P := crossP10 15) (by decide +kernel)

theorem crossRow10_15 : ∀ j, 16 ≤ j → j < 50 → crossP10 15 j = true := crossc10_15_0

theorem crossc10_16_0 : ∀ j, 17 ≤ j → j < 50 → crossP10 16 j = true :=
  range_of_all (lo := 17) (len := 33) (P := crossP10 16) (by decide +kernel)

theorem crossRow10_16 : ∀ j, 17 ≤ j → j < 50 → crossP10 16 j = true := crossc10_16_0

theorem crossc10_17_0 : ∀ j, 18 ≤ j → j < 50 → crossP10 17 j = true :=
  range_of_all (lo := 18) (len := 32) (P := crossP10 17) (by decide +kernel)

theorem crossRow10_17 : ∀ j, 18 ≤ j → j < 50 → crossP10 17 j = true := crossc10_17_0

end Erdos634.Draft.Wk73
