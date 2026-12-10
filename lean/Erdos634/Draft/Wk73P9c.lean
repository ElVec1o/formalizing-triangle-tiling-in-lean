import Erdos634.Draft.Wk73P9b

/-!
# Wk73P9c: own-side tests of the separating edges for `n = 9`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(9, 3)` (36 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  For every piece and edge: the edge normal has norm `>= 1` and the piece lies on the inner side (exact ties on the edge itself).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem ownc9_8 : ∀ j, 8 ≤ j → j < 9 → (List.range 4).all (fun k => ownPik9 j k) = true :=
  range_of_all (lo := 8) (len := 1) (P := fun j => (List.range 4).all (fun k => ownPik9 j k)) (by decide +kernel)

theorem ownc9_9 : ∀ j, 9 ≤ j → j < 10 → (List.range 4).all (fun k => ownPik9 j k) = true :=
  range_of_all (lo := 9) (len := 1) (P := fun j => (List.range 4).all (fun k => ownPik9 j k)) (by decide +kernel)

theorem ownc9_10 : ∀ j, 10 ≤ j → j < 11 → (List.range 4).all (fun k => ownPik9 j k) = true :=
  range_of_all (lo := 10) (len := 1) (P := fun j => (List.range 4).all (fun k => ownPik9 j k)) (by decide +kernel)

theorem ownc9_11 : ∀ j, 11 ≤ j → j < 12 → (List.range 4).all (fun k => ownPik9 j k) = true :=
  range_of_all (lo := 11) (len := 1) (P := fun j => (List.range 4).all (fun k => ownPik9 j k)) (by decide +kernel)

end Erdos634.Draft.Wk73
