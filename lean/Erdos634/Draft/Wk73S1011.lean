import Erdos634.Draft.Wk73S1010

/-!
# Wk73S1011: cross conditions of the separating edges, rows for `n = 10`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(10, 4)` (50 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc10_42_0 : ∀ j, 43 ≤ j → j < 50 → crossP10 42 j = true :=
  range_of_all (lo := 43) (len := 7) (P := crossP10 42) (by decide +kernel)

theorem crossRow10_42 : ∀ j, 43 ≤ j → j < 50 → crossP10 42 j = true := crossc10_42_0

theorem crossc10_43_0 : ∀ j, 44 ≤ j → j < 50 → crossP10 43 j = true :=
  range_of_all (lo := 44) (len := 6) (P := crossP10 43) (by decide +kernel)

theorem crossRow10_43 : ∀ j, 44 ≤ j → j < 50 → crossP10 43 j = true := crossc10_43_0

theorem crossc10_44_0 : ∀ j, 45 ≤ j → j < 50 → crossP10 44 j = true :=
  range_of_all (lo := 45) (len := 5) (P := crossP10 44) (by decide +kernel)

theorem crossRow10_44 : ∀ j, 45 ≤ j → j < 50 → crossP10 44 j = true := crossc10_44_0

theorem crossc10_45_0 : ∀ j, 46 ≤ j → j < 50 → crossP10 45 j = true :=
  range_of_all (lo := 46) (len := 4) (P := crossP10 45) (by decide +kernel)

theorem crossRow10_45 : ∀ j, 46 ≤ j → j < 50 → crossP10 45 j = true := crossc10_45_0

end Erdos634.Draft.Wk73
