import Erdos634.Draft.Wk73S107

/-!
# Wk73S108: cross conditions of the separating edges, rows for `n = 10`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(10, 4)` (50 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc10_30_0 : ∀ j, 31 ≤ j → j < 50 → crossP10 30 j = true :=
  range_of_all (lo := 31) (len := 19) (P := crossP10 30) (by decide +kernel)

theorem crossRow10_30 : ∀ j, 31 ≤ j → j < 50 → crossP10 30 j = true := crossc10_30_0

theorem crossc10_31_0 : ∀ j, 32 ≤ j → j < 50 → crossP10 31 j = true :=
  range_of_all (lo := 32) (len := 18) (P := crossP10 31) (by decide +kernel)

theorem crossRow10_31 : ∀ j, 32 ≤ j → j < 50 → crossP10 31 j = true := crossc10_31_0

theorem crossc10_32_0 : ∀ j, 33 ≤ j → j < 50 → crossP10 32 j = true :=
  range_of_all (lo := 33) (len := 17) (P := crossP10 32) (by decide +kernel)

theorem crossRow10_32 : ∀ j, 33 ≤ j → j < 50 → crossP10 32 j = true := crossc10_32_0

theorem crossc10_33_0 : ∀ j, 34 ≤ j → j < 50 → crossP10 33 j = true :=
  range_of_all (lo := 34) (len := 16) (P := crossP10 33) (by decide +kernel)

theorem crossRow10_33 : ∀ j, 34 ≤ j → j < 50 → crossP10 33 j = true := crossc10_33_0

end Erdos634.Draft.Wk73
