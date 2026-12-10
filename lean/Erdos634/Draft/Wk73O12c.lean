import Erdos634.Draft.Wk73O12b

/-!
# Wk73O12c: containment tests for `n = 12`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Every corner satisfies all `n` side inequalities of the regular polygon (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem contc12_8 : ∀ j, 77 ≤ j → j < 80 → contP12 j = true :=
  range_of_all (lo := 77) (len := 3) (P := contP12) (by decide +kernel)

theorem contc12_9 : ∀ j, 80 ≤ j → j < 83 → contP12 j = true :=
  range_of_all (lo := 80) (len := 3) (P := contP12) (by decide +kernel)

theorem contc12_10 : ∀ j, 83 ≤ j → j < 84 → contP12 j = true :=
  range_of_all (lo := 83) (len := 1) (P := contP12) (by decide +kernel)

end Erdos634.Draft.Wk73
