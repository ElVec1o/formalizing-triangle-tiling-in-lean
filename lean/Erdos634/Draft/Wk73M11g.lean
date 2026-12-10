import Erdos634.Draft.Wk73M11f

/-!
# Wk73M11g: the literal dyadic enclosures contain the tight enclosures of the corner coordinates (`n = 11`)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Checked once per piece range; afterwards the separation and containment tests use the literals.
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem ivWc11_24 : ∀ j, 24 ≤ j → j < 25 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 24) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_25 : ∀ j, 25 ≤ j → j < 26 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 25) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_26 : ∀ j, 26 ≤ j → j < 27 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 26) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_27 : ∀ j, 27 ≤ j → j < 28 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 27) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

end Erdos634.Draft.Wk73
