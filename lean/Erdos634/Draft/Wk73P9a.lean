import Erdos634.Draft.Wk73O9c

/-!
# Wk73P9a: own-side tests of the separating edges for `n = 9`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(9, 3)` (36 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  For every piece and edge: the edge normal has norm `>= 1` and the piece lies on the inner side (exact ties on the edge itself).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem ownc9_0 : ∀ j, 0 ≤ j → j < 1 → (List.range 4).all (fun k => ownPik9 j k) = true :=
  range_of_all (lo := 0) (len := 1) (P := fun j => (List.range 4).all (fun k => ownPik9 j k)) (by decide +kernel)

theorem ownc9_1 : ∀ j, 1 ≤ j → j < 2 → (List.range 4).all (fun k => ownPik9 j k) = true :=
  range_of_all (lo := 1) (len := 1) (P := fun j => (List.range 4).all (fun k => ownPik9 j k)) (by decide +kernel)

theorem ownc9_2 : ∀ j, 2 ≤ j → j < 3 → (List.range 4).all (fun k => ownPik9 j k) = true :=
  range_of_all (lo := 2) (len := 1) (P := fun j => (List.range 4).all (fun k => ownPik9 j k)) (by decide +kernel)

theorem ownc9_3 : ∀ j, 3 ≤ j → j < 4 → (List.range 4).all (fun k => ownPik9 j k) = true :=
  range_of_all (lo := 3) (len := 1) (P := fun j => (List.range 4).all (fun k => ownPik9 j k)) (by decide +kernel)

end Erdos634.Draft.Wk73
