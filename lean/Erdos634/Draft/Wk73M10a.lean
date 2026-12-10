import Erdos634.Draft.Wk73L10

/-!
# Wk73M10a: the literal dyadic enclosures contain the tight enclosures of the corner coordinates (`n = 10`)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(10, 4)` (50 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Checked once per piece range; afterwards the separation and containment tests use the literals.
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem ivWc10_0 : ∀ j, 0 ≤ j → j < 14 → (List.range 4).all (fun k => ivWok10 j k) = true :=
  range_of_all (lo := 0) (len := 14) (P := fun j => (List.range 4).all (fun k => ivWok10 j k)) (by decide +kernel)

theorem ivWc10_1 : ∀ j, 14 ≤ j → j < 28 → (List.range 4).all (fun k => ivWok10 j k) = true :=
  range_of_all (lo := 14) (len := 14) (P := fun j => (List.range 4).all (fun k => ivWok10 j k)) (by decide +kernel)

theorem ivWc10_2 : ∀ j, 28 ≤ j → j < 42 → (List.range 4).all (fun k => ivWok10 j k) = true :=
  range_of_all (lo := 28) (len := 14) (P := fun j => (List.range 4).all (fun k => ivWok10 j k)) (by decide +kernel)

theorem ivWc10_3 : ∀ j, 42 ≤ j → j < 50 → (List.range 4).all (fun k => ivWok10 j k) = true :=
  range_of_all (lo := 42) (len := 8) (P := fun j => (List.range 4).all (fun k => ivWok10 j k)) (by decide +kernel)

end Erdos634.Draft.Wk73
