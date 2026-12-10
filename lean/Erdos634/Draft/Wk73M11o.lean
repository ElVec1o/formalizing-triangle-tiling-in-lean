import Erdos634.Draft.Wk73M11n

/-!
# Wk73M11o: the literal dyadic enclosures contain the tight enclosures of the corner coordinates (`n = 11`)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Checked once per piece range; afterwards the separation and containment tests use the literals.
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem ivWc11_56 : ∀ j, 56 ≤ j → j < 57 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 56) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_57 : ∀ j, 57 ≤ j → j < 58 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 57) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_58 : ∀ j, 58 ≤ j → j < 59 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 58) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_59 : ∀ j, 59 ≤ j → j < 60 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 59) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

end Erdos634.Draft.Wk73
