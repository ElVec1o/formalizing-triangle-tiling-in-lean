import Erdos634.Draft.Wk73M11o

/-!
# Wk73M11p: the literal dyadic enclosures contain the tight enclosures of the corner coordinates (`n = 11`)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Checked once per piece range; afterwards the separation and containment tests use the literals.
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem ivWc11_60 : ∀ j, 60 ≤ j → j < 61 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 60) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_61 : ∀ j, 61 ≤ j → j < 62 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 61) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_62 : ∀ j, 62 ≤ j → j < 63 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 62) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

theorem ivWc11_63 : ∀ j, 63 ≤ j → j < 64 → (List.range 4).all (fun k => ivWok11 j k) = true :=
  range_of_all (lo := 63) (len := 1) (P := fun j => (List.range 4).all (fun k => ivWok11 j k)) (by decide +kernel)

end Erdos634.Draft.Wk73
