import Erdos634.Draft.Wk73P12d

/-!
# Wk73P12e: own-side tests of the separating edges for `n = 12`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  For every piece and edge: the edge normal has norm `>= 1` and the piece lies on the inner side (exact ties on the edge itself).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem ownc12_16 : ∀ j, 32 ≤ j → j < 34 → (List.range 4).all (fun k => ownPik12 j k) = true :=
  range_of_all (lo := 32) (len := 2) (P := fun j => (List.range 4).all (fun k => ownPik12 j k)) (by decide +kernel)

theorem ownc12_17 : ∀ j, 34 ≤ j → j < 36 → (List.range 4).all (fun k => ownPik12 j k) = true :=
  range_of_all (lo := 34) (len := 2) (P := fun j => (List.range 4).all (fun k => ownPik12 j k)) (by decide +kernel)

theorem ownc12_18 : ∀ j, 36 ≤ j → j < 38 → (List.range 4).all (fun k => ownPik12 j k) = true :=
  range_of_all (lo := 36) (len := 2) (P := fun j => (List.range 4).all (fun k => ownPik12 j k)) (by decide +kernel)

theorem ownc12_19 : ∀ j, 38 ≤ j → j < 40 → (List.range 4).all (fun k => ownPik12 j k) = true :=
  range_of_all (lo := 38) (len := 2) (P := fun j => (List.range 4).all (fun k => ownPik12 j k)) (by decide +kernel)

end Erdos634.Draft.Wk73
