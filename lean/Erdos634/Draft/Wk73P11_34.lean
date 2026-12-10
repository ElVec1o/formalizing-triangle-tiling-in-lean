import Erdos634.Draft.Wk73P11_33

/-!
# Wk73P11_34: own-side tests of the separating edges, one (piece, edge) per theorem for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  For every used (piece, edge): the edge normal has norm `>= 1` and the piece lies on the inner side (exact ties on the edge itself).
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem ownik11_46_0 : ownPik11 46 0 = true := by decide +kernel

theorem ownik11_46_3 : ownPik11 46 3 = true := by decide +kernel

theorem ownrow11_46 : (List.range 4).all (fun k => ownPik11 46 k) = true := by
  rw [List.all_eq_true]
  intro k hk
  have hk' := List.mem_range.mp hk
  interval_cases k
  · exact ownik11_46_0
  · decide +kernel
  · decide +kernel
  · exact ownik11_46_3

theorem ownik11_47_0 : ownPik11 47 0 = true := by decide +kernel

theorem ownik11_47_3 : ownPik11 47 3 = true := by decide +kernel

theorem ownrow11_47 : (List.range 4).all (fun k => ownPik11 47 k) = true := by
  rw [List.all_eq_true]
  intro k hk
  have hk' := List.mem_range.mp hk
  interval_cases k
  · exact ownik11_47_0
  · decide +kernel
  · decide +kernel
  · exact ownik11_47_3

end Erdos634.Draft.Wk73
