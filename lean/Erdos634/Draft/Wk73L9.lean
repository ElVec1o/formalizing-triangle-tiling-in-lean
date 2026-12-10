import Erdos634.Draft.Wk73K9

/-!
# Wk73L9: exact kernel tests (Chebyshev table, positivity, area identity) for `n = 9`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(9, 3)` (36 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  `decide +kernel` on closed terms; no `native_decide`.
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem xy_ok9 : xyOK ctx9 9 XYf9 = true := xyOK_of_x (by decide +kernel)

theorem R8_pos9 : FA9.pos R8f9 = true := by decide +kernel

/-- ring symmetry: every scale equals the scale of the first piece of its ring (exact zero tests, no products) -/
theorem ringEq_all9 : ∀ i, i < 36 → ringEqOK FA9 pd9 9 i = true := by
  have h : (List.range 36).all (fun i => ringEqOKx TW9 pd9 9 i) = true := by decide +kernel
  intro i hi
  rw [List.all_eq_true] at h
  exact ringEqOK_of_x (h i (List.mem_range.mpr hi))

/-- positivity of the scales of the `k + 1` ring representatives -/
theorem posRing9 : (List.range (3 + 1)).all (fun r => FA9.pos (lamN FA9 pd9 (r * 9))) = true := by decide +kernel

/-- the area identity on the ring representatives -/
theorem area_ring9 : FA9.isZero (areaExprR FA9 ctx9 9 (3 + 1) R8f9 (fun r => lamN FA9 pd9 (r * 9))) = true :=
  fast_isZero_of_exact (by decide +kernel)

end Erdos634.Draft.Wk73
