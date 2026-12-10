import Erdos634.Draft.Wk73M11m

/-!
# Wk73M11n: the literal dyadic enclosures contain the tight enclosures of the corner coordinates (`n = 11`)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Checked once per piece range; afterwards the separation and containment tests use the literals.
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem ivWc11_52 : ∀ j, 52 ≤ j → j < 53 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 52) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_53 : ∀ j, 53 ≤ j → j < 54 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 53) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_54 : ∀ j, 54 ≤ j → j < 55 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 54) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_55 : ∀ j, 55 ≤ j → j < 56 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 55) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

end Erdos634.Draft.Wk73
