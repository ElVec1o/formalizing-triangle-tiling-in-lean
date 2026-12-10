import Erdos634.Draft.Wk73P12h

/-!
# Wk73P12i: own-side tests of the separating edges for `n = 12`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  For every piece and edge: the edge normal has norm `>= 1` and the piece lies on the inner side (exact ties on the edge itself).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem ownc12_32 : ∀ j, 64 ≤ j → j < 66 → (List.range 4).all (fun k => ownPik12 j k) = true :=
  range_of_all (lo := 64) (len := 2) (P := fun j => (List.range 4).all (fun k => ownPik12 j k)) (by decide +kernel)

theorem ownc12_33 : ∀ j, 66 ≤ j → j < 68 → (List.range 4).all (fun k => ownPik12 j k) = true :=
  range_of_all (lo := 66) (len := 2) (P := fun j => (List.range 4).all (fun k => ownPik12 j k)) (by decide +kernel)

theorem ownc12_34 : ∀ j, 68 ≤ j → j < 70 → (List.range 4).all (fun k => ownPik12 j k) = true :=
  range_of_all (lo := 68) (len := 2) (P := fun j => (List.range 4).all (fun k => ownPik12 j k)) (by decide +kernel)

theorem ownc12_35 : ∀ j, 70 ≤ j → j < 72 → (List.range 4).all (fun k => ownPik12 j k) = true :=
  range_of_all (lo := 70) (len := 2) (P := fun j => (List.range 4).all (fun k => ownPik12 j k)) (by decide +kernel)

end Erdos634.Draft.Wk73
