import Erdos634.Draft.Wk73S105

/-!
# Wk73S106: cross conditions of the separating edges, rows for `n = 10`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(10, 4)` (50 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc10_22_0 : ∀ j, 23 ≤ j → j < 50 → crossP10 22 j = true :=
  range_of_all (lo := 23) (len := 27) (P := crossP10 22) (by decide +kernel)

theorem crossRow10_22 : ∀ j, 23 ≤ j → j < 50 → crossP10 22 j = true := crossc10_22_0

theorem crossc10_23_0 : ∀ j, 24 ≤ j → j < 50 → crossP10 23 j = true :=
  range_of_all (lo := 24) (len := 26) (P := crossP10 23) (by decide +kernel)

theorem crossRow10_23 : ∀ j, 24 ≤ j → j < 50 → crossP10 23 j = true := crossc10_23_0

theorem crossc10_24_0 : ∀ j, 25 ≤ j → j < 50 → crossP10 24 j = true :=
  range_of_all (lo := 25) (len := 25) (P := crossP10 24) (by decide +kernel)

theorem crossRow10_24 : ∀ j, 25 ≤ j → j < 50 → crossP10 24 j = true := crossc10_24_0

theorem crossc10_25_0 : ∀ j, 26 ≤ j → j < 50 → crossP10 25 j = true :=
  range_of_all (lo := 26) (len := 24) (P := crossP10 25) (by decide +kernel)

theorem crossRow10_25 : ∀ j, 26 ≤ j → j < 50 → crossP10 25 j = true := crossc10_25_0

end Erdos634.Draft.Wk73
