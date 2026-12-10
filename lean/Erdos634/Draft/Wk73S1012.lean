import Erdos634.Draft.Wk73S1011

/-!
# Wk73S1012: cross conditions of the separating edges, rows for `n = 10`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(10, 4)` (50 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc10_46_0 : ∀ j, 47 ≤ j → j < 50 → crossP10 46 j = true :=
  range_of_all (lo := 47) (len := 3) (P := crossP10 46) (by decide +kernel)

theorem crossRow10_46 : ∀ j, 47 ≤ j → j < 50 → crossP10 46 j = true := crossc10_46_0

theorem crossc10_47_0 : ∀ j, 48 ≤ j → j < 50 → crossP10 47 j = true :=
  range_of_all (lo := 48) (len := 2) (P := crossP10 47) (by decide +kernel)

theorem crossRow10_47 : ∀ j, 48 ≤ j → j < 50 → crossP10 47 j = true := crossc10_47_0

theorem crossc10_48_0 : ∀ j, 49 ≤ j → j < 50 → crossP10 48 j = true :=
  range_of_all (lo := 49) (len := 1) (P := crossP10 48) (by decide +kernel)

theorem crossRow10_48 : ∀ j, 49 ≤ j → j < 50 → crossP10 48 j = true := crossc10_48_0

end Erdos634.Draft.Wk73
