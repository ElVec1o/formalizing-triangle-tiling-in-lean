import Erdos634.Draft.Wk73M11a

/-!
# Wk73M11b: the literal dyadic enclosures contain the tight enclosures of the corner coordinates (`n = 11`)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Checked once per piece range; afterwards the separation and containment tests use the literals.
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem ivWc11_4 : ∀ j, 4 ≤ j → j < 5 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 4) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_5 : ∀ j, 5 ≤ j → j < 6 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 5) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_6 : ∀ j, 6 ≤ j → j < 7 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 6) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_7 : ∀ j, 7 ≤ j → j < 8 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 7) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

end Erdos634.Draft.Wk73
