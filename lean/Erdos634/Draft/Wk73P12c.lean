import Erdos634.Draft.Wk73P12b

/-!
# Wk73P12c: own-side tests of the separating edges for `n = 12`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  For every piece and edge: the edge normal has norm `>= 1` and the piece lies on the inner side (exact ties on the edge itself).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem ownc12_8 : ∀ j, 16 ≤ j → j < 18 → (List.range 4).all (fun k => ownPik12 j k) = true :=
  range_of_all (lo := 16) (len := 2) (P := fun j => (List.range 4).all (fun k => ownPik12 j k)) (by decide +kernel)

theorem ownc12_9 : ∀ j, 18 ≤ j → j < 20 → (List.range 4).all (fun k => ownPik12 j k) = true :=
  range_of_all (lo := 18) (len := 2) (P := fun j => (List.range 4).all (fun k => ownPik12 j k)) (by decide +kernel)

theorem ownc12_10 : ∀ j, 20 ≤ j → j < 22 → (List.range 4).all (fun k => ownPik12 j k) = true :=
  range_of_all (lo := 20) (len := 2) (P := fun j => (List.range 4).all (fun k => ownPik12 j k)) (by decide +kernel)

theorem ownc12_11 : ∀ j, 22 ≤ j → j < 24 → (List.range 4).all (fun k => ownPik12 j k) = true :=
  range_of_all (lo := 22) (len := 2) (P := fun j => (List.range 4).all (fun k => ownPik12 j k)) (by decide +kernel)

end Erdos634.Draft.Wk73
