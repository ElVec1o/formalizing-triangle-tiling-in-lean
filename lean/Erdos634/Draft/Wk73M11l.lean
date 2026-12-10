import Erdos634.Draft.Wk73M11k

/-!
# Wk73M11l: the literal dyadic enclosures contain the tight enclosures of the corner coordinates (`n = 11`)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Checked once per piece range; afterwards the separation and containment tests use the literals.
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem ivWc11_44 : ∀ j, 44 ≤ j → j < 45 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 44) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_45 : ∀ j, 45 ≤ j → j < 46 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 45) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_46 : ∀ j, 46 ≤ j → j < 47 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 46) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_47 : ∀ j, 47 ≤ j → j < 48 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 47) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

end Erdos634.Draft.Wk73
