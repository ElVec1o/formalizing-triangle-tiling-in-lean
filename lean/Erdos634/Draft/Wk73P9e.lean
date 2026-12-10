import Erdos634.Draft.Wk73P9d

/-!
# Wk73P9e: own-side tests of the separating edges for `n = 9`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(9, 3)` (36 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  For every piece and edge: the edge normal has norm `>= 1` and the piece lies on the inner side (exact ties on the edge itself).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem ownc9_16 : ∀ j, 16 ≤ j → j < 17 → (List.range 4).all (fun k => ownPik9 j k) = true :=
  range_of_all (lo := 16) (len := 1) (P := fun j => (List.range 4).all (fun k => ownPik9 j k)) (by decide +kernel)

theorem ownc9_17 : ∀ j, 17 ≤ j → j < 18 → (List.range 4).all (fun k => ownPik9 j k) = true :=
  range_of_all (lo := 17) (len := 1) (P := fun j => (List.range 4).all (fun k => ownPik9 j k)) (by decide +kernel)

theorem ownc9_18 : ∀ j, 18 ≤ j → j < 19 → (List.range 4).all (fun k => ownPik9 j k) = true :=
  range_of_all (lo := 18) (len := 1) (P := fun j => (List.range 4).all (fun k => ownPik9 j k)) (by decide +kernel)

theorem ownc9_19 : ∀ j, 19 ≤ j → j < 20 → (List.range 4).all (fun k => ownPik9 j k) = true :=
  range_of_all (lo := 19) (len := 1) (P := fun j => (List.range 4).all (fun k => ownPik9 j k)) (by decide +kernel)

end Erdos634.Draft.Wk73
