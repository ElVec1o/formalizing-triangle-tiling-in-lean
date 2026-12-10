import Erdos634.Draft.Wk73S95

/-!
# Wk73S96: cross conditions of the separating edges, rows for `n = 9`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(9, 3)` (36 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc9_18_0 : ∀ j, 19 ≤ j → j < 36 → crossP9 18 j = true :=
  range_of_all (lo := 19) (len := 17) (P := crossP9 18) (by decide +kernel)

theorem crossRow9_18 : ∀ j, 19 ≤ j → j < 36 → crossP9 18 j = true := crossc9_18_0

theorem crossc9_19_0 : ∀ j, 20 ≤ j → j < 36 → crossP9 19 j = true :=
  range_of_all (lo := 20) (len := 16) (P := crossP9 19) (by decide +kernel)

theorem crossRow9_19 : ∀ j, 20 ≤ j → j < 36 → crossP9 19 j = true := crossc9_19_0

theorem crossc9_20_0 : ∀ j, 21 ≤ j → j < 36 → crossP9 20 j = true :=
  range_of_all (lo := 21) (len := 15) (P := crossP9 20) (by decide +kernel)

theorem crossRow9_20 : ∀ j, 21 ≤ j → j < 36 → crossP9 20 j = true := crossc9_20_0

theorem crossc9_21_0 : ∀ j, 22 ≤ j → j < 36 → crossP9 21 j = true :=
  range_of_all (lo := 22) (len := 14) (P := crossP9 21) (by decide +kernel)

theorem crossRow9_21 : ∀ j, 22 ≤ j → j < 36 → crossP9 21 j = true := crossc9_21_0

end Erdos634.Draft.Wk73
