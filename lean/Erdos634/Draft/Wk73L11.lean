import Erdos634.Draft.Wk73K11

/-!
# Wk73L11: exact kernel tests (Chebyshev table, positivity, area identity) for `n = 11`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(11, 5)` (66 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  `decide +kernel` on closed terms; no `native_decide`.
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem xy_ok11 : xyOK ctx11 11 XYf11 = true := xyOK_of_x (by decide +kernel)

theorem R8_pos11 : FA11.pos R8f11 = true := by decide +kernel

/-- ring symmetry: every scale equals the scale of the first piece of its ring (exact zero tests, no products) -/
theorem ringEq_all11 : ∀ i, i < 66 → ringEqOK FA11 pd11 11 i = true := by
  have h : (List.range 66).all (fun i => ringEqOKx TW11 pd11 11 i) = true := by decide +kernel
  intro i hi
  rw [List.all_eq_true] at h
  exact ringEqOK_of_x (h i (List.mem_range.mpr hi))

/-- positivity of the scales of the `k + 1` ring representatives -/
theorem posRing11 : (List.range (5 + 1)).all (fun r => FA11.pos (lamN FA11 pd11 (r * 11))) = true := by decide +kernel

/-- the area identity on the ring representatives -/
theorem area_ring11 : FA11.isZero (areaExprR FA11 ctx11 11 (5 + 1) R8f11 (fun r => lamN FA11 pd11 (r * 11))) = true :=
  fast_isZero_of_exact (by decide +kernel)

end Erdos634.Draft.Wk73
