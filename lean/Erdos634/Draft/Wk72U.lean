import Erdos634.Draft.Wk72T

/-!
# Wk72U: DCG 19 Theorem 2 for `n = 7`: `thm2_n7 : Thm2Stmt 7`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, Discrete Comput. Geom. 19 (1998) 411-425, Theorem 2
(the regular `n`-gon is a finite union of similar symmetric trapezoids; the print gives the `n = 7` chain: a hexagon `H` of three trapezoids, seven copies).
The construction below is the `k = 2` member of the family `C(7, k)` found in `internal notes` (21 trapezoids similar to `T_1(x)` with legs 1, bases `x + t`, `x`, base angle `2π/7`,
`x` the root `0.4846486425…` of `a_2(x) = 0`); its exact placement is OURS.  Statement: `Thm2Stmt 7` (`Wk56A`): every regular heptagon of every apothem is a union, with pairwise
disjoint interiors, of finitely many pairwise similar symmetric trapezoids of ONE model `(c, b, h)`.  Proved by `thm2_of_cover_W` (generic: exact containment, separation and area tests)
on the data `Wk72K`; the exact tests are `Wk72L`..`Wk72T`.  Not claimed: the bridge `s(R_7) = ∞` (Prop 1).
-/

namespace Erdos634.Draft.Wk72

open Erdos634.Draft.Wk56

theorem row_of {i : Fin 21}
    (h : (List.finRange 21).all (fun j => !decide (i < j) || sepOKW A3 (W7 i) (W7 j) (sepE i j)) = true) :
    ∀ j : Fin 21, i < j → sepOKW A3 (W7 i) (W7 j) (sepE i j) = true := by
  intro j hij
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at h
  have := h j
  simpa [hij] using this

theorem sep_all : ∀ i j : Fin 21, i < j → sepOKW A3 (W7 i) (W7 j) (sepE i j) = true := by
  intro i j hij
  rcases i with ⟨i, hi⟩
  interval_cases i
  · exact row_of (i := ⟨0, hi⟩) sepRow0 j hij
  · exact row_of (i := ⟨1, hi⟩) sepRow1 j hij
  · exact row_of (i := ⟨2, hi⟩) sepRow2 j hij
  · exact row_of (i := ⟨3, hi⟩) sepRow3 j hij
  · exact row_of (i := ⟨4, hi⟩) sepRow4 j hij
  · exact row_of (i := ⟨5, hi⟩) sepRow5 j hij
  · exact row_of (i := ⟨6, hi⟩) sepRow6 j hij
  · exact row_of (i := ⟨7, hi⟩) sepRow7 j hij
  · exact row_of (i := ⟨8, hi⟩) sepRow8 j hij
  · exact row_of (i := ⟨9, hi⟩) sepRow9 j hij
  · exact row_of (i := ⟨10, hi⟩) sepRow10 j hij
  · exact row_of (i := ⟨11, hi⟩) sepRow11 j hij
  · exact row_of (i := ⟨12, hi⟩) sepRow12 j hij
  · exact row_of (i := ⟨13, hi⟩) sepRow13 j hij
  · exact row_of (i := ⟨14, hi⟩) sepRow14 j hij
  · exact row_of (i := ⟨15, hi⟩) sepRow15 j hij
  · exact row_of (i := ⟨16, hi⟩) sepRow16 j hij
  · exact row_of (i := ⟨17, hi⟩) sepRow17 j hij
  · exact row_of (i := ⟨18, hi⟩) sepRow18 j hij
  · exact row_of (i := ⟨19, hi⟩) sepRow19 j hij
  · exact row_of (i := ⟨20, hi⟩) sepRow20 j hij

/-- DCG 19, Theorem 2 for `n = 7`: the regular heptagon (any apothem) is a finite union of similar symmetric trapezoids with disjoint interiors. -/
theorem thm2_n7 : Thm2Stmt 7 := by
  refine thm2_of_cover_W 7 (by norm_num) C7 R87 R8_pos pd7 W7 XY7 ?_ xy7_ok ?_ ?_ ?_ area7
  · intro i
    have := pos7
    simp only [List.all_eq_true, List.mem_finRange, true_implies] at this
    exact this i
  · intro i
    have := vtx7
    simp only [List.all_eq_true, List.mem_finRange, true_implies] at this
    exact this i
  · intro i
    have := cont7
    simp only [List.all_eq_true, List.mem_finRange, true_implies] at this
    exact this i
  · intro i j hij
    exact ⟨sepE i j, sep_all i j hij⟩

end Erdos634.Draft.Wk72
