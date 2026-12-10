import Erdos634.Draft.Wk73S104

/-!
# Wk73S105: cross conditions of the separating edges, rows for `n = 10`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(10, 4)` (50 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc10_18_0 : ∀ j, 19 ≤ j → j < 50 → crossP10 18 j = true :=
  range_of_all (lo := 19) (len := 31) (P := crossP10 18) (by decide +kernel)

theorem crossRow10_18 : ∀ j, 19 ≤ j → j < 50 → crossP10 18 j = true := crossc10_18_0

theorem crossc10_19_0 : ∀ j, 20 ≤ j → j < 50 → crossP10 19 j = true :=
  range_of_all (lo := 20) (len := 30) (P := crossP10 19) (by decide +kernel)

theorem crossRow10_19 : ∀ j, 20 ≤ j → j < 50 → crossP10 19 j = true := crossc10_19_0

theorem crossc10_20_0 : ∀ j, 21 ≤ j → j < 50 → crossP10 20 j = true :=
  range_of_all (lo := 21) (len := 29) (P := crossP10 20) (by decide +kernel)

theorem crossRow10_20 : ∀ j, 21 ≤ j → j < 50 → crossP10 20 j = true := crossc10_20_0

theorem crossc10_21_0 : ∀ j, 22 ≤ j → j < 50 → crossP10 21 j = true :=
  range_of_all (lo := 22) (len := 28) (P := crossP10 21) (by decide +kernel)

theorem crossRow10_21 : ∀ j, 22 ≤ j → j < 50 → crossP10 21 j = true := crossc10_21_0

end Erdos634.Draft.Wk73
