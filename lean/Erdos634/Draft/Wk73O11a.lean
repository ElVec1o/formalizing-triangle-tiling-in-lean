import Erdos634.Draft.Wk73N11_65

/-!
# Wk73O11a: containment tests for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Every corner satisfies all `n` side inequalities of the regular polygon (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem contc11_0 : ∀ j, 0 ≤ j → j < 14 → contP11 j = true :=
  range_of_all (lo := 0) (len := 14) (P := contP11) (by decide +kernel)

theorem contc11_1 : ∀ j, 14 ≤ j → j < 28 → contP11 j = true :=
  range_of_all (lo := 14) (len := 14) (P := contP11) (by decide +kernel)

theorem contc11_2 : ∀ j, 28 ≤ j → j < 42 → contP11 j = true :=
  range_of_all (lo := 28) (len := 14) (P := contP11) (by decide +kernel)

theorem contc11_3 : ∀ j, 42 ≤ j → j < 46 → contP11 j = true :=
  range_of_all (lo := 42) (len := 4) (P := contP11) (by decide +kernel)

end Erdos634.Draft.Wk73
