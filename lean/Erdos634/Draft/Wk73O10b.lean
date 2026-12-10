import Erdos634.Draft.Wk73O10a

/-!
# Wk73O10b: containment tests for `n = 10`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(10, 4)` (50 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Every corner satisfies all `n` side inequalities of the regular polygon (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem contc10_4 : ∀ j, 40 ≤ j → j < 43 → contP10 j = true :=
  range_of_all (lo := 40) (len := 3) (P := contP10) (by decide +kernel)

theorem contc10_5 : ∀ j, 43 ≤ j → j < 46 → contP10 j = true :=
  range_of_all (lo := 43) (len := 3) (P := contP10) (by decide +kernel)

theorem contc10_6 : ∀ j, 46 ≤ j → j < 49 → contP10 j = true :=
  range_of_all (lo := 46) (len := 3) (P := contP10) (by decide +kernel)

theorem contc10_7 : ∀ j, 49 ≤ j → j < 50 → contP10 j = true :=
  range_of_all (lo := 49) (len := 1) (P := contP10) (by decide +kernel)

end Erdos634.Draft.Wk73
