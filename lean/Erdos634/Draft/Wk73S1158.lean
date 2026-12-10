import Erdos634.Draft.Wk73S1157

/-!
# Wk73S1158: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_43_2 : ∀ j, 50 ≤ j → j < 66 → crossP11 43 j = true :=
  range_of_all (lo := 50) (len := 16) (P := crossP11 43) (by decide +kernel)

theorem crossRow11_43 : ∀ j, 44 ≤ j → j < 66 → crossP11 43 j = true := (union_range (union_range crossc11_43_0 crossc11_43_1) crossc11_43_2)

theorem crossc11_44_0 : ∀ j, 45 ≤ j → j < 61 → crossP11 44 j = true :=
  range_of_all (lo := 45) (len := 16) (P := crossP11 44) (by decide +kernel)

theorem crossc11_44_1 : ∀ j, 61 ≤ j → j < 62 → crossP11 44 j = true :=
  range_of_all (lo := 61) (len := 1) (P := crossP11 44) (by decide +kernel)

theorem crossc11_44_2 : ∀ j, 62 ≤ j → j < 66 → crossP11 44 j = true :=
  range_of_all (lo := 62) (len := 4) (P := crossP11 44) (by decide +kernel)

theorem crossRow11_44 : ∀ j, 45 ≤ j → j < 66 → crossP11 44 j = true := (union_range (union_range crossc11_44_0 crossc11_44_1) crossc11_44_2)

end Erdos634.Draft.Wk73
