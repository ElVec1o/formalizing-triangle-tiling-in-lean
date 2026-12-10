import Erdos634.Draft.Wk73L11

/-!
# Wk73M11a: the literal dyadic enclosures contain the tight enclosures of the corner coordinates (`n = 11`)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Checked once per piece range; afterwards the separation and containment tests use the literals.
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem ivWc11_0 : ∀ j, 0 ≤ j → j < 1 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 0) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_1 : ∀ j, 1 ≤ j → j < 2 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 1) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_2 : ∀ j, 2 ≤ j → j < 3 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 2) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_3 : ∀ j, 3 ≤ j → j < 4 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 3) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

end Erdos634.Draft.Wk73
