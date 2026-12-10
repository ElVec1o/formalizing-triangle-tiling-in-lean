import Erdos634.Draft.Wk73N10d

/-!
# Wk73O10a: containment tests for `n = 10`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(10, 4)` (50 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Every corner satisfies all `n` side inequalities of the regular polygon (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem contc10_0 : ∀ j, 0 ≤ j → j < 14 → contP10 j = true :=
  range_of_all (lo := 0) (len := 14) (P := contP10) (by decide +kernel)

theorem contc10_1 : ∀ j, 14 ≤ j → j < 28 → contP10 j = true :=
  range_of_all (lo := 14) (len := 14) (P := contP10) (by decide +kernel)

theorem contc10_2 : ∀ j, 28 ≤ j → j < 35 → contP10 j = true :=
  range_of_all (lo := 28) (len := 7) (P := contP10) (by decide +kernel)

theorem contc10_3 : ∀ j, 35 ≤ j → j < 40 → contP10 j = true :=
  range_of_all (lo := 35) (len := 5) (P := contP10) (by decide +kernel)

end Erdos634.Draft.Wk73
