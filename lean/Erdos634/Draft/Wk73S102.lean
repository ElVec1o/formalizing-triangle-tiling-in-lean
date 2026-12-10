import Erdos634.Draft.Wk73S101

/-!
# Wk73S102: cross conditions of the separating edges, rows for `n = 10`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(10, 4)` (50 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc10_6_0 : ∀ j, 7 ≤ j → j < 50 → crossP10 6 j = true :=
  range_of_all (lo := 7) (len := 43) (P := crossP10 6) (by decide +kernel)

theorem crossRow10_6 : ∀ j, 7 ≤ j → j < 50 → crossP10 6 j = true := crossc10_6_0

theorem crossc10_7_0 : ∀ j, 8 ≤ j → j < 50 → crossP10 7 j = true :=
  range_of_all (lo := 8) (len := 42) (P := crossP10 7) (by decide +kernel)

theorem crossRow10_7 : ∀ j, 8 ≤ j → j < 50 → crossP10 7 j = true := crossc10_7_0

theorem crossc10_8_0 : ∀ j, 9 ≤ j → j < 50 → crossP10 8 j = true :=
  range_of_all (lo := 9) (len := 41) (P := crossP10 8) (by decide +kernel)

theorem crossRow10_8 : ∀ j, 9 ≤ j → j < 50 → crossP10 8 j = true := crossc10_8_0

theorem crossc10_9_0 : ∀ j, 10 ≤ j → j < 50 → crossP10 9 j = true :=
  range_of_all (lo := 10) (len := 40) (P := crossP10 9) (by decide +kernel)

theorem crossRow10_9 : ∀ j, 10 ≤ j → j < 50 → crossP10 9 j = true := crossc10_9_0

end Erdos634.Draft.Wk73
