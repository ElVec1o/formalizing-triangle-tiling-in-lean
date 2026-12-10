import Erdos634.Draft.Wk73O11a

/-!
# Wk73O11b: containment tests for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Every corner satisfies all `n` side inequalities of the regular polygon (sign tests on literal enclosures, exact ties).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem contc11_4 : ∀ j, 46 ≤ j → j < 48 → contP11 j = true :=
  range_of_all (lo := 46) (len := 2) (P := contP11) (by decide +kernel)

theorem contc11_5 : ∀ j, 48 ≤ j → j < 50 → contP11 j = true :=
  range_of_all (lo := 48) (len := 2) (P := contP11) (by decide +kernel)

theorem contc11_6 : ∀ j, 50 ≤ j → j < 52 → contP11 j = true :=
  range_of_all (lo := 50) (len := 2) (P := contP11) (by decide +kernel)

theorem contc11_7 : ∀ j, 52 ≤ j → j < 54 → contP11 j = true :=
  range_of_all (lo := 52) (len := 2) (P := contP11) (by decide +kernel)

end Erdos634.Draft.Wk73
