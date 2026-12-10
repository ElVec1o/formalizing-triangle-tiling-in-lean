import Erdos634.Draft.Wk73S100

/-!
# Wk73S101: cross conditions of the separating edges, rows for `n = 10`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(10, 4)` (50 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc10_2_0 : ∀ j, 3 ≤ j → j < 50 → crossP10 2 j = true :=
  range_of_all (lo := 3) (len := 47) (P := crossP10 2) (by decide +kernel)

theorem crossRow10_2 : ∀ j, 3 ≤ j → j < 50 → crossP10 2 j = true := crossc10_2_0

theorem crossc10_3_0 : ∀ j, 4 ≤ j → j < 50 → crossP10 3 j = true :=
  range_of_all (lo := 4) (len := 46) (P := crossP10 3) (by decide +kernel)

theorem crossRow10_3 : ∀ j, 4 ≤ j → j < 50 → crossP10 3 j = true := crossc10_3_0

theorem crossc10_4_0 : ∀ j, 5 ≤ j → j < 50 → crossP10 4 j = true :=
  range_of_all (lo := 5) (len := 45) (P := crossP10 4) (by decide +kernel)

theorem crossRow10_4 : ∀ j, 5 ≤ j → j < 50 → crossP10 4 j = true := crossc10_4_0

theorem crossc10_5_0 : ∀ j, 6 ≤ j → j < 50 → crossP10 5 j = true :=
  range_of_all (lo := 6) (len := 44) (P := crossP10 5) (by decide +kernel)

theorem crossRow10_5 : ∀ j, 6 ≤ j → j < 50 → crossP10 5 j = true := crossc10_5_0

end Erdos634.Draft.Wk73
