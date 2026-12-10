import Erdos634.Draft.Wk73M11j

/-!
# Wk73M11k: the literal dyadic enclosures contain the tight enclosures of the corner coordinates (`n = 11`)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Checked once per piece range; afterwards the separation and containment tests use the literals.
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem ivWc11_40 : ∀ j, 40 ≤ j → j < 41 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 40) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_41 : ∀ j, 41 ≤ j → j < 42 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 41) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_42 : ∀ j, 42 ≤ j → j < 43 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 42) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_43 : ∀ j, 43 ≤ j → j < 44 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 43) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

end Erdos634.Draft.Wk73
