import Erdos634.Draft.Wk73P12g

/-!
# Wk73P12h: own-side tests of the separating edges for `n = 12`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  For every piece and edge: the edge normal has norm `>= 1` and the piece lies on the inner side (exact ties on the edge itself).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem ownc12_28 : ∀ j, 56 ≤ j → j < 58 → (List.range 4).all (fun k => ownPik12 j k) = true :=
  range_of_all (lo := 56) (len := 2) (P := fun j => (List.range 4).all (fun k => ownPik12 j k)) (by decide +kernel)

theorem ownc12_29 : ∀ j, 58 ≤ j → j < 60 → (List.range 4).all (fun k => ownPik12 j k) = true :=
  range_of_all (lo := 58) (len := 2) (P := fun j => (List.range 4).all (fun k => ownPik12 j k)) (by decide +kernel)

theorem ownc12_30 : ∀ j, 60 ≤ j → j < 62 → (List.range 4).all (fun k => ownPik12 j k) = true :=
  range_of_all (lo := 60) (len := 2) (P := fun j => (List.range 4).all (fun k => ownPik12 j k)) (by decide +kernel)

theorem ownc12_31 : ∀ j, 62 ≤ j → j < 64 → (List.range 4).all (fun k => ownPik12 j k) = true :=
  range_of_all (lo := 62) (len := 2) (P := fun j => (List.range 4).all (fun k => ownPik12 j k)) (by decide +kernel)

end Erdos634.Draft.Wk73
