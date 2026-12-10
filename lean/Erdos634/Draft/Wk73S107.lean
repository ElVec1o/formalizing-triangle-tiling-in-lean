import Erdos634.Draft.Wk73S106

/-!
# Wk73S107: cross conditions of the separating edges, rows for `n = 10`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(10, 4)` (50 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc10_26_0 : ∀ j, 27 ≤ j → j < 50 → crossP10 26 j = true :=
  range_of_all (lo := 27) (len := 23) (P := crossP10 26) (by decide +kernel)

theorem crossRow10_26 : ∀ j, 27 ≤ j → j < 50 → crossP10 26 j = true := crossc10_26_0

theorem crossc10_27_0 : ∀ j, 28 ≤ j → j < 50 → crossP10 27 j = true :=
  range_of_all (lo := 28) (len := 22) (P := crossP10 27) (by decide +kernel)

theorem crossRow10_27 : ∀ j, 28 ≤ j → j < 50 → crossP10 27 j = true := crossc10_27_0

theorem crossc10_28_0 : ∀ j, 29 ≤ j → j < 50 → crossP10 28 j = true :=
  range_of_all (lo := 29) (len := 21) (P := crossP10 28) (by decide +kernel)

theorem crossRow10_28 : ∀ j, 29 ≤ j → j < 50 → crossP10 28 j = true := crossc10_28_0

theorem crossc10_29_0 : ∀ j, 30 ≤ j → j < 50 → crossP10 29 j = true :=
  range_of_all (lo := 30) (len := 20) (P := crossP10 29) (by decide +kernel)

theorem crossRow10_29 : ∀ j, 30 ≤ j → j < 50 → crossP10 29 j = true := crossc10_29_0

end Erdos634.Draft.Wk73
