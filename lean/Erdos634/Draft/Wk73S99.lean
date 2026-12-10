import Erdos634.Draft.Wk73S98

/-!
# Wk73S99: cross conditions of the separating edges, rows for `n = 9`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(9, 3)` (36 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc9_30_0 : ∀ j, 31 ≤ j → j < 36 → crossP9 30 j = true :=
  range_of_all (lo := 31) (len := 5) (P := crossP9 30) (by decide +kernel)

theorem crossRow9_30 : ∀ j, 31 ≤ j → j < 36 → crossP9 30 j = true := crossc9_30_0

theorem crossc9_31_0 : ∀ j, 32 ≤ j → j < 36 → crossP9 31 j = true :=
  range_of_all (lo := 32) (len := 4) (P := crossP9 31) (by decide +kernel)

theorem crossRow9_31 : ∀ j, 32 ≤ j → j < 36 → crossP9 31 j = true := crossc9_31_0

theorem crossc9_32_0 : ∀ j, 33 ≤ j → j < 36 → crossP9 32 j = true :=
  range_of_all (lo := 33) (len := 3) (P := crossP9 32) (by decide +kernel)

theorem crossRow9_32 : ∀ j, 33 ≤ j → j < 36 → crossP9 32 j = true := crossc9_32_0

theorem crossc9_33_0 : ∀ j, 34 ≤ j → j < 36 → crossP9 33 j = true :=
  range_of_all (lo := 34) (len := 2) (P := crossP9 33) (by decide +kernel)

theorem crossRow9_33 : ∀ j, 34 ≤ j → j < 36 → crossP9 33 j = true := crossc9_33_0

end Erdos634.Draft.Wk73
