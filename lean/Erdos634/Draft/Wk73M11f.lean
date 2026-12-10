import Erdos634.Draft.Wk73M11e

/-!
# Wk73M11f: the literal dyadic enclosures contain the tight enclosures of the corner coordinates (`n = 11`)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Checked once per piece range; afterwards the separation and containment tests use the literals.
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem ivWc11_20 : ∀ j, 20 ≤ j → j < 21 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 20) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_21 : ∀ j, 21 ≤ j → j < 22 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 21) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_22 : ∀ j, 22 ≤ j → j < 23 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 22) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_23 : ∀ j, 23 ≤ j → j < 24 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 23) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

end Erdos634.Draft.Wk73
