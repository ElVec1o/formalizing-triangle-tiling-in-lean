import Erdos634.Draft.Wk73P10a

/-!
# Wk73P10b: own-side tests of the separating edges for `n = 10`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(10, 4)` (50 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  For every piece and edge: the edge normal has norm `>= 1` and the piece lies on the inner side (exact ties on the edge itself).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem ownc10_4 : ∀ j, 8 ≤ j → j < 10 → (List.range 4).all (fun k => ownPik10 j k) = true :=
  range_of_all (lo := 8) (len := 2) (P := fun j => (List.range 4).all (fun k => ownPik10 j k)) (by decide +kernel)

theorem ownc10_5 : ∀ j, 10 ≤ j → j < 12 → (List.range 4).all (fun k => ownPik10 j k) = true :=
  range_of_all (lo := 10) (len := 2) (P := fun j => (List.range 4).all (fun k => ownPik10 j k)) (by decide +kernel)

theorem ownc10_6 : ∀ j, 12 ≤ j → j < 14 → (List.range 4).all (fun k => ownPik10 j k) = true :=
  range_of_all (lo := 12) (len := 2) (P := fun j => (List.range 4).all (fun k => ownPik10 j k)) (by decide +kernel)

theorem ownc10_7 : ∀ j, 14 ≤ j → j < 16 → (List.range 4).all (fun k => ownPik10 j k) = true :=
  range_of_all (lo := 14) (len := 2) (P := fun j => (List.range 4).all (fun k => ownPik10 j k)) (by decide +kernel)

end Erdos634.Draft.Wk73
