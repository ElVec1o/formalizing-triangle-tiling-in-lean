import Erdos634.Draft.Wk73M12a

/-!
# Wk73M12b: the literal dyadic enclosures contain the tight enclosures of the corner coordinates (`n = 12`)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  Checked once per piece range; afterwards the separation and containment tests use the literals.
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem ivWc12_4 : ∀ j, 56 ≤ j → j < 70 → (List.range 4).all (fun k => ivWok12 j k) = true :=
  range_of_all (lo := 56) (len := 14) (P := fun j => (List.range 4).all (fun k => ivWok12 j k)) (by decide +kernel)

theorem ivWc12_5 : ∀ j, 70 ≤ j → j < 84 → (List.range 4).all (fun k => ivWok12 j k) = true :=
  range_of_all (lo := 70) (len := 14) (P := fun j => (List.range 4).all (fun k => ivWok12 j k)) (by decide +kernel)

end Erdos634.Draft.Wk73
