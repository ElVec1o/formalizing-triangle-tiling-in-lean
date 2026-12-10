import Erdos634.Draft.Wk73S1215

/-!
# Wk73S1216: cross conditions of the separating edges, rows for `n = 12`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Each pair of pieces has a separating edge of one of them (certificate `sepL`); the other piece lies on the outer side (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem crossc12_58_0 : ∀ j, 59 ≤ j → j < 84 → crossP12 58 j = true :=
  range_of_all (lo := 59) (len := 25) (P := crossP12 58) (by decide +kernel)

theorem crossRow12_58 : ∀ j, 59 ≤ j → j < 84 → crossP12 58 j = true := crossc12_58_0

theorem crossc12_59_0 : ∀ j, 60 ≤ j → j < 84 → crossP12 59 j = true :=
  range_of_all (lo := 60) (len := 24) (P := crossP12 59) (by decide +kernel)

theorem crossRow12_59 : ∀ j, 60 ≤ j → j < 84 → crossP12 59 j = true := crossc12_59_0

theorem crossc12_60_0 : ∀ j, 61 ≤ j → j < 84 → crossP12 60 j = true :=
  range_of_all (lo := 61) (len := 23) (P := crossP12 60) (by decide +kernel)

theorem crossRow12_60 : ∀ j, 61 ≤ j → j < 84 → crossP12 60 j = true := crossc12_60_0

theorem crossc12_61_0 : ∀ j, 62 ≤ j → j < 84 → crossP12 61 j = true :=
  range_of_all (lo := 62) (len := 22) (P := crossP12 61) (by decide +kernel)

theorem crossRow12_61 : ∀ j, 62 ≤ j → j < 84 → crossP12 61 j = true := crossc12_61_0

end Erdos634.Draft.Wk73
