import Erdos634.Draft.Wk73P10d

/-!
# Wk73P10e: own-side tests of the separating edges for `n = 10`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(10, 4)` (50 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  For every piece and edge: the edge normal has norm `>= 1` and the piece lies on the inner side (exact ties on the edge itself).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem ownc10_16 : ∀ j, 32 ≤ j → j < 34 → (List.range 4).all (fun k => ownPik10 j k) = true :=
  range_of_all (lo := 32) (len := 2) (P := fun j => (List.range 4).all (fun k => ownPik10 j k)) (by decide +kernel)

theorem ownc10_17 : ∀ j, 34 ≤ j → j < 36 → (List.range 4).all (fun k => ownPik10 j k) = true :=
  range_of_all (lo := 34) (len := 2) (P := fun j => (List.range 4).all (fun k => ownPik10 j k)) (by decide +kernel)

theorem ownc10_18 : ∀ j, 36 ≤ j → j < 38 → (List.range 4).all (fun k => ownPik10 j k) = true :=
  range_of_all (lo := 36) (len := 2) (P := fun j => (List.range 4).all (fun k => ownPik10 j k)) (by decide +kernel)

theorem ownc10_19 : ∀ j, 38 ≤ j → j < 40 → (List.range 4).all (fun k => ownPik10 j k) = true :=
  range_of_all (lo := 38) (len := 2) (P := fun j => (List.range 4).all (fun k => ownPik10 j k)) (by decide +kernel)

end Erdos634.Draft.Wk73
