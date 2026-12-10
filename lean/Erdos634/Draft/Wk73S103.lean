import Erdos634.Draft.Wk73S102

/-!
# Wk73S103: cross conditions of the separating edges, rows for `n = 10`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(10, 4)` (50 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc10_10_0 : ∀ j, 11 ≤ j → j < 50 → crossP10 10 j = true :=
  range_of_all (lo := 11) (len := 39) (P := crossP10 10) (by decide +kernel)

theorem crossRow10_10 : ∀ j, 11 ≤ j → j < 50 → crossP10 10 j = true := crossc10_10_0

theorem crossc10_11_0 : ∀ j, 12 ≤ j → j < 50 → crossP10 11 j = true :=
  range_of_all (lo := 12) (len := 38) (P := crossP10 11) (by decide +kernel)

theorem crossRow10_11 : ∀ j, 12 ≤ j → j < 50 → crossP10 11 j = true := crossc10_11_0

theorem crossc10_12_0 : ∀ j, 13 ≤ j → j < 50 → crossP10 12 j = true :=
  range_of_all (lo := 13) (len := 37) (P := crossP10 12) (by decide +kernel)

theorem crossRow10_12 : ∀ j, 13 ≤ j → j < 50 → crossP10 12 j = true := crossc10_12_0

theorem crossc10_13_0 : ∀ j, 14 ≤ j → j < 50 → crossP10 13 j = true :=
  range_of_all (lo := 14) (len := 36) (P := crossP10 13) (by decide +kernel)

theorem crossRow10_13 : ∀ j, 14 ≤ j → j < 50 → crossP10 13 j = true := crossc10_13_0

end Erdos634.Draft.Wk73
