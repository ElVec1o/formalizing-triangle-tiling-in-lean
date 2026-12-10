import Erdos634.Draft.Wk73S92

/-!
# Wk73S93: cross conditions of the separating edges, rows for `n = 9`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(9, 3)` (36 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc9_6_0 : ∀ j, 7 ≤ j → j < 36 → crossP9 6 j = true :=
  range_of_all (lo := 7) (len := 29) (P := crossP9 6) (by decide +kernel)

theorem crossRow9_6 : ∀ j, 7 ≤ j → j < 36 → crossP9 6 j = true := crossc9_6_0

theorem crossc9_7_0 : ∀ j, 8 ≤ j → j < 36 → crossP9 7 j = true :=
  range_of_all (lo := 8) (len := 28) (P := crossP9 7) (by decide +kernel)

theorem crossRow9_7 : ∀ j, 8 ≤ j → j < 36 → crossP9 7 j = true := crossc9_7_0

theorem crossc9_8_0 : ∀ j, 9 ≤ j → j < 36 → crossP9 8 j = true :=
  range_of_all (lo := 9) (len := 27) (P := crossP9 8) (by decide +kernel)

theorem crossRow9_8 : ∀ j, 9 ≤ j → j < 36 → crossP9 8 j = true := crossc9_8_0

theorem crossc9_9_0 : ∀ j, 10 ≤ j → j < 36 → crossP9 9 j = true :=
  range_of_all (lo := 10) (len := 26) (P := crossP9 9) (by decide +kernel)

theorem crossRow9_9 : ∀ j, 10 ≤ j → j < 36 → crossP9 9 j = true := crossc9_9_0

end Erdos634.Draft.Wk73
