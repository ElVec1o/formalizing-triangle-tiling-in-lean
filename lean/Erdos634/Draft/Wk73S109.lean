import Erdos634.Draft.Wk73S108

/-!
# Wk73S109: cross conditions of the separating edges, rows for `n = 10`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(10, 4)` (50 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc10_34_0 : ∀ j, 35 ≤ j → j < 50 → crossP10 34 j = true :=
  range_of_all (lo := 35) (len := 15) (P := crossP10 34) (by decide +kernel)

theorem crossRow10_34 : ∀ j, 35 ≤ j → j < 50 → crossP10 34 j = true := crossc10_34_0

theorem crossc10_35_0 : ∀ j, 36 ≤ j → j < 50 → crossP10 35 j = true :=
  range_of_all (lo := 36) (len := 14) (P := crossP10 35) (by decide +kernel)

theorem crossRow10_35 : ∀ j, 36 ≤ j → j < 50 → crossP10 35 j = true := crossc10_35_0

theorem crossc10_36_0 : ∀ j, 37 ≤ j → j < 50 → crossP10 36 j = true :=
  range_of_all (lo := 37) (len := 13) (P := crossP10 36) (by decide +kernel)

theorem crossRow10_36 : ∀ j, 37 ≤ j → j < 50 → crossP10 36 j = true := crossc10_36_0

theorem crossc10_37_0 : ∀ j, 38 ≤ j → j < 50 → crossP10 37 j = true :=
  range_of_all (lo := 38) (len := 12) (P := crossP10 37) (by decide +kernel)

theorem crossRow10_37 : ∀ j, 38 ≤ j → j < 50 → crossP10 37 j = true := crossc10_37_0

end Erdos634.Draft.Wk73
