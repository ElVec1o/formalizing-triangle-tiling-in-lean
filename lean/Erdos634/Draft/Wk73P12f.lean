import Erdos634.Draft.Wk73P12e

/-!
# Wk73P12f: own-side tests of the separating edges for `n = 12`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  For every piece and edge: the edge normal has norm `>= 1` and the piece lies on the inner side (exact ties on the edge itself).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem ownc12_20 : ∀ j, 40 ≤ j → j < 42 → (List.range 4).all (fun k => ownPik12 j k) = true :=
  range_of_all (lo := 40) (len := 2) (P := fun j => (List.range 4).all (fun k => ownPik12 j k)) (by decide +kernel)

theorem ownc12_21 : ∀ j, 42 ≤ j → j < 44 → (List.range 4).all (fun k => ownPik12 j k) = true :=
  range_of_all (lo := 42) (len := 2) (P := fun j => (List.range 4).all (fun k => ownPik12 j k)) (by decide +kernel)

theorem ownc12_22 : ∀ j, 44 ≤ j → j < 46 → (List.range 4).all (fun k => ownPik12 j k) = true :=
  range_of_all (lo := 44) (len := 2) (P := fun j => (List.range 4).all (fun k => ownPik12 j k)) (by decide +kernel)

theorem ownc12_23 : ∀ j, 46 ≤ j → j < 48 → (List.range 4).all (fun k => ownPik12 j k) = true :=
  range_of_all (lo := 46) (len := 2) (P := fun j => (List.range 4).all (fun k => ownPik12 j k)) (by decide +kernel)

end Erdos634.Draft.Wk73
