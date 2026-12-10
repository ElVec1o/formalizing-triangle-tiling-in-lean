import Erdos634.Draft.Wk73O9b

/-!
# Wk73O9c: containment tests for `n = 9`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(9, 3)` (36 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Every corner satisfies all `n` side inequalities of the regular polygon (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem contc9_8 : ∀ j, 35 ≤ j → j < 36 → contP9 j = true :=
  range_of_all (lo := 35) (len := 1) (P := contP9) (by decide +kernel)

end Erdos634.Draft.Wk73
