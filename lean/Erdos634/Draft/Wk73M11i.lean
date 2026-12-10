import Erdos634.Draft.Wk73M11h

/-!
# Wk73M11i: the literal dyadic enclosures contain the tight enclosures of the corner coordinates (`n = 11`)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Checked once per piece range; afterwards the separation and containment tests use the literals.
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem ivWc11_32 : ∀ j, 32 ≤ j → j < 33 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 32) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_33 : ∀ j, 33 ≤ j → j < 34 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 33) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_34 : ∀ j, 34 ≤ j → j < 35 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 34) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_35 : ∀ j, 35 ≤ j → j < 36 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 35) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

end Erdos634.Draft.Wk73
