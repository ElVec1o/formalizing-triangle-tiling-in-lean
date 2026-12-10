import Erdos634.Draft.Wk73M11l

/-!
# Wk73M11m: the literal dyadic enclosures contain the tight enclosures of the corner coordinates (`n = 11`)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Checked once per piece range; afterwards the separation and containment tests use the literals.
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem ivWc11_48 : ∀ j, 48 ≤ j → j < 49 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 48) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_49 : ∀ j, 49 ≤ j → j < 50 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 49) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_50 : ∀ j, 50 ≤ j → j < 51 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 50) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_51 : ∀ j, 51 ≤ j → j < 52 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 51) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

end Erdos634.Draft.Wk73
