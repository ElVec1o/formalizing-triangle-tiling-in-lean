import Erdos634.Draft.Wk73O12a

/-!
# Wk73O12b: containment tests for `n = 12`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Every corner satisfies all `n` side inequalities of the regular polygon (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem contc12_4 : ∀ j, 56 ≤ j → j < 65 → contP12 j = true :=
  range_of_all (lo := 56) (len := 9) (P := contP12) (by decide +kernel)

theorem contc12_5 : ∀ j, 65 ≤ j → j < 70 → contP12 j = true :=
  range_of_all (lo := 65) (len := 5) (P := contP12) (by decide +kernel)

theorem contc12_6 : ∀ j, 70 ≤ j → j < 74 → contP12 j = true :=
  range_of_all (lo := 70) (len := 4) (P := contP12) (by decide +kernel)

theorem contc12_7 : ∀ j, 74 ≤ j → j < 77 → contP12 j = true :=
  range_of_all (lo := 74) (len := 3) (P := contP12) (by decide +kernel)

end Erdos634.Draft.Wk73
