import Erdos634.Draft.Wk73S109

/-!
# Wk73S1010: cross conditions of the separating edges, rows for `n = 10`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(10, 4)` (50 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc10_38_0 : ∀ j, 39 ≤ j → j < 50 → crossP10 38 j = true :=
  range_of_all (lo := 39) (len := 11) (P := crossP10 38) (by decide +kernel)

theorem crossRow10_38 : ∀ j, 39 ≤ j → j < 50 → crossP10 38 j = true := crossc10_38_0

theorem crossc10_39_0 : ∀ j, 40 ≤ j → j < 50 → crossP10 39 j = true :=
  range_of_all (lo := 40) (len := 10) (P := crossP10 39) (by decide +kernel)

theorem crossRow10_39 : ∀ j, 40 ≤ j → j < 50 → crossP10 39 j = true := crossc10_39_0

theorem crossc10_40_0 : ∀ j, 41 ≤ j → j < 50 → crossP10 40 j = true :=
  range_of_all (lo := 41) (len := 9) (P := crossP10 40) (by decide +kernel)

theorem crossRow10_40 : ∀ j, 41 ≤ j → j < 50 → crossP10 40 j = true := crossc10_40_0

theorem crossc10_41_0 : ∀ j, 42 ≤ j → j < 50 → crossP10 41 j = true :=
  range_of_all (lo := 42) (len := 8) (P := crossP10 41) (by decide +kernel)

theorem crossRow10_41 : ∀ j, 42 ≤ j → j < 50 → crossP10 41 j = true := crossc10_41_0

end Erdos634.Draft.Wk73
