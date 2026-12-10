import Erdos634.Draft.Wk73S1221

/-!
# Wk73S1222: cross conditions of the separating edges, rows for `n = 12`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc12_82_0 : ∀ j, 83 ≤ j → j < 84 → crossP12 82 j = true :=
  range_of_all (lo := 83) (len := 1) (P := crossP12 82) (by decide +kernel)

theorem crossRow12_82 : ∀ j, 83 ≤ j → j < 84 → crossP12 82 j = true := crossc12_82_0

end Erdos634.Draft.Wk73
