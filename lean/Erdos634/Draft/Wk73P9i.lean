import Erdos634.Draft.Wk73P9h

/-!
# Wk73P9i: own-side tests of the separating edges for `n = 9`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(9, 3)` (36 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  For every piece and edge: the edge normal has norm `>= 1` and the piece lies on the inner side (exact ties on the edge itself).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem ownc9_32 : ∀ j, 32 ≤ j → j < 33 → (List.range 4).all (fun k => ownPik9 j k) = true :=
  range_of_all (lo := 32) (len := 1) (P := fun j => (List.range 4).all (fun k => ownPik9 j k)) (by decide +kernel)

theorem ownc9_33 : ∀ j, 33 ≤ j → j < 34 → (List.range 4).all (fun k => ownPik9 j k) = true :=
  range_of_all (lo := 33) (len := 1) (P := fun j => (List.range 4).all (fun k => ownPik9 j k)) (by decide +kernel)

theorem ownc9_34 : ∀ j, 34 ≤ j → j < 35 → (List.range 4).all (fun k => ownPik9 j k) = true :=
  range_of_all (lo := 34) (len := 1) (P := fun j => (List.range 4).all (fun k => ownPik9 j k)) (by decide +kernel)

theorem ownc9_35 : ∀ j, 35 ≤ j → j < 36 → (List.range 4).all (fun k => ownPik9 j k) = true :=
  range_of_all (lo := 35) (len := 1) (P := fun j => (List.range 4).all (fun k => ownPik9 j k)) (by decide +kernel)

end Erdos634.Draft.Wk73
