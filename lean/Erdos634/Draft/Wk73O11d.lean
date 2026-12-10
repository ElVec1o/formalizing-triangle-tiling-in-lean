import Erdos634.Draft.Wk73O11c

/-!
# Wk73O11d: containment tests for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Every corner satisfies all `n` side inequalities of the regular polygon (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem contc11_12 : ∀ j, 59 ≤ j → j < 60 → contP11 j = true :=
  range_of_all (lo := 59) (len := 1) (P := contP11) (by decide +kernel)

theorem contc11_13 : ∀ j, 60 ≤ j → j < 61 → contP11 j = true :=
  range_of_all (lo := 60) (len := 1) (P := contP11) (by decide +kernel)

theorem contc11_14 : ∀ j, 61 ≤ j → j < 62 → contP11 j = true :=
  range_of_all (lo := 61) (len := 1) (P := contP11) (by decide +kernel)

theorem contc11_15 : ∀ j, 62 ≤ j → j < 63 → contP11 j = true :=
  range_of_all (lo := 62) (len := 1) (P := contP11) (by decide +kernel)

end Erdos634.Draft.Wk73
