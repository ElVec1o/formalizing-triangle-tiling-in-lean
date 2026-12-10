import Erdos634.Draft.Wk73S127

/-!
# Wk73S128: cross conditions of the separating edges, rows for `n = 12`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc12_26_0 : ∀ j, 27 ≤ j → j < 84 → crossP12 26 j = true :=
  range_of_all (lo := 27) (len := 57) (P := crossP12 26) (by decide +kernel)

theorem crossRow12_26 : ∀ j, 27 ≤ j → j < 84 → crossP12 26 j = true := crossc12_26_0

theorem crossc12_27_0 : ∀ j, 28 ≤ j → j < 84 → crossP12 27 j = true :=
  range_of_all (lo := 28) (len := 56) (P := crossP12 27) (by decide +kernel)

theorem crossRow12_27 : ∀ j, 28 ≤ j → j < 84 → crossP12 27 j = true := crossc12_27_0

theorem crossc12_28_0 : ∀ j, 29 ≤ j → j < 84 → crossP12 28 j = true :=
  range_of_all (lo := 29) (len := 55) (P := crossP12 28) (by decide +kernel)

theorem crossRow12_28 : ∀ j, 29 ≤ j → j < 84 → crossP12 28 j = true := crossc12_28_0

theorem crossc12_29_0 : ∀ j, 30 ≤ j → j < 84 → crossP12 29 j = true :=
  range_of_all (lo := 30) (len := 54) (P := crossP12 29) (by decide +kernel)

theorem crossRow12_29 : ∀ j, 30 ≤ j → j < 84 → crossP12 29 j = true := crossc12_29_0

end Erdos634.Draft.Wk73
