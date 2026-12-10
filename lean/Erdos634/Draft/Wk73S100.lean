import Erdos634.Draft.Wk73P10g

/-!
# Wk73S100: cross conditions of the separating edges, rows for `n = 10`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(10, 4)` (50 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc10_0_0 : ∀ j, 1 ≤ j → j < 24 → crossP10 0 j = true :=
  range_of_all (lo := 1) (len := 23) (P := crossP10 0) (by decide +kernel)

theorem crossc10_0_1 : ∀ j, 24 ≤ j → j < 50 → crossP10 0 j = true :=
  range_of_all (lo := 24) (len := 26) (P := crossP10 0) (by decide +kernel)

theorem crossRow10_0 : ∀ j, 1 ≤ j → j < 50 → crossP10 0 j = true := (union_range crossc10_0_0 crossc10_0_1)

theorem crossc10_1_0 : ∀ j, 2 ≤ j → j < 42 → crossP10 1 j = true :=
  range_of_all (lo := 2) (len := 40) (P := crossP10 1) (by decide +kernel)

theorem crossc10_1_1 : ∀ j, 42 ≤ j → j < 50 → crossP10 1 j = true :=
  range_of_all (lo := 42) (len := 8) (P := crossP10 1) (by decide +kernel)

theorem crossRow10_1 : ∀ j, 2 ≤ j → j < 50 → crossP10 1 j = true := (union_range crossc10_1_0 crossc10_1_1)

end Erdos634.Draft.Wk73
