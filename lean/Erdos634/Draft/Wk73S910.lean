import Erdos634.Draft.Wk73S99

/-!
# Wk73S910: cross conditions of the separating edges, rows for `n = 9`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(9, 3)` (36 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc9_34_0 : ∀ j, 35 ≤ j → j < 36 → crossP9 34 j = true :=
  range_of_all (lo := 35) (len := 1) (P := crossP9 34) (by decide +kernel)

theorem crossRow9_34 : ∀ j, 35 ≤ j → j < 36 → crossP9 34 j = true := crossc9_34_0

end Erdos634.Draft.Wk73
