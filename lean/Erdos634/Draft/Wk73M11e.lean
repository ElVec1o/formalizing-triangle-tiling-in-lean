import Erdos634.Draft.Wk73M11d

/-!
# Wk73M11e: the literal dyadic enclosures contain the tight enclosures of the corner coordinates (`n = 11`)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Checked once per piece range; afterwards the separation and containment tests use the literals.
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem ivWc11_16 : ∀ j, 16 ≤ j → j < 17 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 16) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_17 : ∀ j, 17 ≤ j → j < 18 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 17) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_18 : ∀ j, 18 ≤ j → j < 19 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 18) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_19 : ∀ j, 19 ≤ j → j < 20 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 19) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

end Erdos634.Draft.Wk73
