import Erdos634.Draft.Wk73P9g

/-!
# Wk73P9h: own-side tests of the separating edges for `n = 9`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(9, 3)` (36 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  For every piece and edge: the edge normal has norm `>= 1` and the piece lies on the inner side (exact ties on the edge itself).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem ownc9_28 : ∀ j, 28 ≤ j → j < 29 → (List.range 4).all (fun k => ownPik9 j k) = true :=
  range_of_all (lo := 28) (len := 1) (P := fun j => (List.range 4).all (fun k => ownPik9 j k)) (by decide +kernel)

theorem ownc9_29 : ∀ j, 29 ≤ j → j < 30 → (List.range 4).all (fun k => ownPik9 j k) = true :=
  range_of_all (lo := 29) (len := 1) (P := fun j => (List.range 4).all (fun k => ownPik9 j k)) (by decide +kernel)

theorem ownc9_30 : ∀ j, 30 ≤ j → j < 31 → (List.range 4).all (fun k => ownPik9 j k) = true :=
  range_of_all (lo := 30) (len := 1) (P := fun j => (List.range 4).all (fun k => ownPik9 j k)) (by decide +kernel)

theorem ownc9_31 : ∀ j, 31 ≤ j → j < 32 → (List.range 4).all (fun k => ownPik9 j k) = true :=
  range_of_all (lo := 31) (len := 1) (P := fun j => (List.range 4).all (fun k => ownPik9 j k)) (by decide +kernel)

end Erdos634.Draft.Wk73
