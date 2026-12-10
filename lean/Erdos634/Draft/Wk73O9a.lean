import Erdos634.Draft.Wk73N9e

/-!
# Wk73O9a: containment tests for `n = 9`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(9, 3)` (36 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Every corner satisfies all `n` side inequalities of the regular polygon (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem contc9_0 : ∀ j, 0 ≤ j → j < 14 → contP9 j = true :=
  range_of_all (lo := 0) (len := 14) (P := contP9) (by decide +kernel)

theorem contc9_1 : ∀ j, 14 ≤ j → j < 21 → contP9 j = true :=
  range_of_all (lo := 14) (len := 7) (P := contP9) (by decide +kernel)

theorem contc9_2 : ∀ j, 21 ≤ j → j < 24 → contP9 j = true :=
  range_of_all (lo := 21) (len := 3) (P := contP9) (by decide +kernel)

theorem contc9_3 : ∀ j, 24 ≤ j → j < 27 → contP9 j = true :=
  range_of_all (lo := 24) (len := 3) (P := contP9) (by decide +kernel)

end Erdos634.Draft.Wk73
