import Erdos634.Draft.Wk73M11c

/-!
# Wk73M11d: the literal dyadic enclosures contain the tight enclosures of the corner coordinates (`n = 11`)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Checked once per piece range; afterwards the separation and containment tests use the literals.
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem ivWc11_12 : ∀ j, 12 ≤ j → j < 13 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 12) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_13 : ∀ j, 13 ≤ j → j < 14 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 13) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_14 : ∀ j, 14 ≤ j → j < 15 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 14) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_15 : ∀ j, 15 ≤ j → j < 16 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 15) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

end Erdos634.Draft.Wk73
