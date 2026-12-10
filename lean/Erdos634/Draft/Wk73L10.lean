import Erdos634.Draft.Wk73K10

/-!
# Wk73L10: exact kernel tests (Chebyshev table, positivity, area identity) for `n = 10`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(10, 4)` (50 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  `decide +kernel` on closed terms; no `native_decide`.
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem xy_ok10 : xyOK ctx10 10 XYf10 = true := xyOK_of_x (by decide +kernel)

noncomputable def posP10 (i : ℕ) : Bool :=
  if h : i < 50 then FA10.pos (pd10 ⟨i, h⟩).lam else true

theorem R8_pos10 : FA10.pos R8f10 = true := by decide +kernel

theorem area_ok10 : areaOK16b ctx10 10 R8f10 pd10 = true := areaOK16b_of_x (by decide +kernel)

theorem posc10_0 : ∀ j, 0 ≤ j → j < 12 → posP10 j = true :=
  range_of_all (lo := 0) (len := 12) (P := posP10) (by decide +kernel)

theorem posc10_1 : ∀ j, 12 ≤ j → j < 24 → posP10 j = true :=
  range_of_all (lo := 12) (len := 12) (P := posP10) (by decide +kernel)

theorem posc10_2 : ∀ j, 24 ≤ j → j < 36 → posP10 j = true :=
  range_of_all (lo := 24) (len := 12) (P := posP10) (by decide +kernel)

theorem posc10_3 : ∀ j, 36 ≤ j → j < 48 → posP10 j = true :=
  range_of_all (lo := 36) (len := 12) (P := posP10) (by decide +kernel)

theorem posc10_4 : ∀ j, 48 ≤ j → j < 50 → posP10 j = true :=
  range_of_all (lo := 48) (len := 2) (P := posP10) (by decide +kernel)

theorem pos_all10 : ∀ j, 0 ≤ j → j < 50 → posP10 j = true := (union_range (union_range (union_range (union_range posc10_0 posc10_1) posc10_2) posc10_3) posc10_4)

end Erdos634.Draft.Wk73
