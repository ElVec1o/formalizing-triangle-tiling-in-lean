import Erdos634.Draft.Wk73M11i

/-!
# Wk73M11j: the literal dyadic enclosures contain the tight enclosures of the corner coordinates (`n = 11`)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Checked once per piece range; afterwards the separation and containment tests use the literals.
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem ivWc11_36 : ∀ j, 36 ≤ j → j < 37 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 36) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_37 : ∀ j, 37 ≤ j → j < 38 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 37) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_38 : ∀ j, 38 ≤ j → j < 39 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 38) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_39 : ∀ j, 39 ≤ j → j < 40 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 39) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

end Erdos634.Draft.Wk73
