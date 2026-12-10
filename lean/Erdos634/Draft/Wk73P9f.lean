import Erdos634.Draft.Wk73P9e

/-!
# Wk73P9f: own-side tests of the separating edges for `n = 9`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(9, 3)` (36 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  For every piece and edge: the edge normal has norm `>= 1` and the piece lies on the inner side (exact ties on the edge itself).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem ownc9_20 : ∀ j, 20 ≤ j → j < 21 → (List.range 4).all (fun k => ownPik9 j k) = true :=
  range_of_all (lo := 20) (len := 1) (P := fun j => (List.range 4).all (fun k => ownPik9 j k)) (by decide +kernel)

theorem ownc9_21 : ∀ j, 21 ≤ j → j < 22 → (List.range 4).all (fun k => ownPik9 j k) = true :=
  range_of_all (lo := 21) (len := 1) (P := fun j => (List.range 4).all (fun k => ownPik9 j k)) (by decide +kernel)

theorem ownc9_22 : ∀ j, 22 ≤ j → j < 23 → (List.range 4).all (fun k => ownPik9 j k) = true :=
  range_of_all (lo := 22) (len := 1) (P := fun j => (List.range 4).all (fun k => ownPik9 j k)) (by decide +kernel)

theorem ownc9_23 : ∀ j, 23 ≤ j → j < 24 → (List.range 4).all (fun k => ownPik9 j k) = true :=
  range_of_all (lo := 23) (len := 1) (P := fun j => (List.range 4).all (fun k => ownPik9 j k)) (by decide +kernel)

end Erdos634.Draft.Wk73
