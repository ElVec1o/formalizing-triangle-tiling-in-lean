import Erdos634.Draft.Wk73S1165

/-!
# Wk73S1166: cross conditions of the separating edges, rows for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc11_55_0 : ∀ j, 56 ≤ j → j < 66 → crossP11 55 j = true :=
  range_of_all (lo := 56) (len := 10) (P := crossP11 55) (by decide +kernel)

theorem crossRow11_55 : ∀ j, 56 ≤ j → j < 66 → crossP11 55 j = true := crossc11_55_0

theorem crossc11_56_0 : ∀ j, 57 ≤ j → j < 66 → crossP11 56 j = true :=
  range_of_all (lo := 57) (len := 9) (P := crossP11 56) (by decide +kernel)

theorem crossRow11_56 : ∀ j, 57 ≤ j → j < 66 → crossP11 56 j = true := crossc11_56_0

theorem crossc11_57_0 : ∀ j, 58 ≤ j → j < 66 → crossP11 57 j = true :=
  range_of_all (lo := 58) (len := 8) (P := crossP11 57) (by decide +kernel)

theorem crossRow11_57 : ∀ j, 58 ≤ j → j < 66 → crossP11 57 j = true := crossc11_57_0

theorem crossc11_58_0 : ∀ j, 59 ≤ j → j < 66 → crossP11 58 j = true :=
  range_of_all (lo := 59) (len := 7) (P := crossP11 58) (by decide +kernel)

theorem crossRow11_58 : ∀ j, 59 ≤ j → j < 66 → crossP11 58 j = true := crossc11_58_0

end Erdos634.Draft.Wk73
