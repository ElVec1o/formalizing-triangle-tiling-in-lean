import Erdos634.Draft.Wk73S1166

/-!
# Wk73S1167: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_59_0 : ∀ j, 60 ≤ j → j < 66 → crossP11 59 j = true :=
  range_of_all (lo := 60) (len := 6) (P := crossP11 59) (by decide +kernel)

theorem crossRow11_59 : ∀ j, 60 ≤ j → j < 66 → crossP11 59 j = true := crossc11_59_0

theorem crossc11_60_0 : ∀ j, 61 ≤ j → j < 66 → crossP11 60 j = true :=
  range_of_all (lo := 61) (len := 5) (P := crossP11 60) (by decide +kernel)

theorem crossRow11_60 : ∀ j, 61 ≤ j → j < 66 → crossP11 60 j = true := crossc11_60_0

theorem crossc11_61_0 : ∀ j, 62 ≤ j → j < 66 → crossP11 61 j = true :=
  range_of_all (lo := 62) (len := 4) (P := crossP11 61) (by decide +kernel)

theorem crossRow11_61 : ∀ j, 62 ≤ j → j < 66 → crossP11 61 j = true := crossc11_61_0

theorem crossc11_62_0 : ∀ j, 63 ≤ j → j < 66 → crossP11 62 j = true :=
  range_of_all (lo := 63) (len := 3) (P := crossP11 62) (by decide +kernel)

theorem crossRow11_62 : ∀ j, 63 ≤ j → j < 66 → crossP11 62 j = true := crossc11_62_0

end Erdos634.Draft.Wk73
