import Erdos634.Draft.Wk73K12

/-!
# Wk73L12: exact kernel tests (Chebyshev table, positivity, area identity) for `n = 12`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, DCG 19 (1998) 411-425, Theorem 2 ("we omit the details" for `n >= 9`).
The chain `C(12, 6)` (84 trapezoids) and its exact coordinates are OURS (`internal notes`; generator `rs_gen` of `internal notes`, untrusted data).  `decide +kernel` on closed terms; no `native_decide`.
-/

namespace Erdos634.Draft.Wk73
open Erdos634.Geometry Erdos634.Draft.Wk72 Erdos634.Draft.Wk56

theorem xy_ok12 : xyOK ctx12 12 XYf12 = true := xyOK_of_x (by decide +kernel)

noncomputable def posP12 (i : ℕ) : Bool :=
  if h : i < 84 then FA12.pos (pd12 ⟨i, h⟩).lam else true

theorem R8_pos12 : FA12.pos R8f12 = true := by decide +kernel

theorem area_ok12 : areaOK16b ctx12 12 R8f12 pd12 = true := areaOK16b_of_x (by decide +kernel)

theorem posc12_0 : ∀ j, 0 ≤ j → j < 12 → posP12 j = true :=
  range_of_all (lo := 0) (len := 12) (P := posP12) (by decide +kernel)

theorem posc12_1 : ∀ j, 12 ≤ j → j < 24 → posP12 j = true :=
  range_of_all (lo := 12) (len := 12) (P := posP12) (by decide +kernel)

theorem posc12_2 : ∀ j, 24 ≤ j → j < 36 → posP12 j = true :=
  range_of_all (lo := 24) (len := 12) (P := posP12) (by decide +kernel)

theorem posc12_3 : ∀ j, 36 ≤ j → j < 48 → posP12 j = true :=
  range_of_all (lo := 36) (len := 12) (P := posP12) (by decide +kernel)

theorem posc12_4 : ∀ j, 48 ≤ j → j < 60 → posP12 j = true :=
  range_of_all (lo := 48) (len := 12) (P := posP12) (by decide +kernel)

theorem posc12_5 : ∀ j, 60 ≤ j → j < 72 → posP12 j = true :=
  range_of_all (lo := 60) (len := 12) (P := posP12) (by decide +kernel)

theorem posc12_6 : ∀ j, 72 ≤ j → j < 84 → posP12 j = true :=
  range_of_all (lo := 72) (len := 12) (P := posP12) (by decide +kernel)

theorem pos_all12 : ∀ j, 0 ≤ j → j < 84 → posP12 j = true := (union_range (union_range (union_range (union_range (union_range (union_range posc12_0 posc12_1) posc12_2) posc12_3) posc12_4) posc12_5) posc12_6)

end Erdos634.Draft.Wk73
