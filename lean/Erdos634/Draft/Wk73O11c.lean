import Erdos634.Draft.Wk73O11b

/-!
# Wk73O11c: containment tests for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Every corner satisfies all `n` side inequalities of the regular polygon (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem contc11_8 : ∀ j, 54 ≤ j → j < 56 → contP11 j = true :=
  range_of_all (lo := 54) (len := 2) (P := contP11) (by decide +kernel)

theorem contc11_9 : ∀ j, 56 ≤ j → j < 57 → contP11 j = true :=
  range_of_all (lo := 56) (len := 1) (P := contP11) (by decide +kernel)

theorem contc11_10 : ∀ j, 57 ≤ j → j < 58 → contP11 j = true :=
  range_of_all (lo := 57) (len := 1) (P := contP11) (by decide +kernel)

theorem contc11_11 : ∀ j, 58 ≤ j → j < 59 → contP11 j = true :=
  range_of_all (lo := 58) (len := 1) (P := contP11) (by decide +kernel)

end Erdos634.Draft.Wk73
