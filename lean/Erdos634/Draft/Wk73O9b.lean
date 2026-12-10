import Erdos634.Draft.Wk73O9a

/-!
# Wk73O9b: containment tests for `n = 9`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(9, 3)` (36 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Every corner satisfies all `n` side inequalities of the regular polygon (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem contc9_4 : ∀ j, 27 ≤ j → j < 29 → contP9 j = true :=
  range_of_all (lo := 27) (len := 2) (P := contP9) (by decide +kernel)

theorem contc9_5 : ∀ j, 29 ≤ j → j < 31 → contP9 j = true :=
  range_of_all (lo := 29) (len := 2) (P := contP9) (by decide +kernel)

theorem contc9_6 : ∀ j, 31 ≤ j → j < 33 → contP9 j = true :=
  range_of_all (lo := 31) (len := 2) (P := contP9) (by decide +kernel)

theorem contc9_7 : ∀ j, 33 ≤ j → j < 35 → contP9 j = true :=
  range_of_all (lo := 33) (len := 2) (P := contP9) (by decide +kernel)

end Erdos634.Draft.Wk73
