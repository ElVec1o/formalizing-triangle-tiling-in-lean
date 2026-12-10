import Erdos634.Draft.Wk73O11d

/-!
# Wk73O11e: containment tests for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Every corner satisfies all `n` side inequalities of the regular polygon (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem contc11_16 : ∀ j, 63 ≤ j → j < 64 → contP11 j = true :=
  range_of_all (lo := 63) (len := 1) (P := contP11) (by decide +kernel)

theorem contc11_17 : ∀ j, 64 ≤ j → j < 65 → contP11 j = true :=
  range_of_all (lo := 64) (len := 1) (P := contP11) (by decide +kernel)

theorem contc11_18 : ∀ j, 65 ≤ j → j < 66 → contP11 j = true :=
  range_of_all (lo := 65) (len := 1) (P := contP11) (by decide +kernel)

end Erdos634.Draft.Wk73
