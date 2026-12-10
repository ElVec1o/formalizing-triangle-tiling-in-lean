import Mathlib
import Erdos634.Draft.Wk84BP_Gamma120_SmallN
import Erdos634.Draft.Wk84BP_Isosceles_Scaling

/-!
# Wk84B1: Beeson, *Tilings of an isosceles triangle* (1206.1974): the N-bounds, through M. Beeson's own Lean proofs (2026-11-28)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.

**Statements and proofs are M. Beeson's** (`Wk84BP_*.lean` = copies, header and import lines changed only, of modules of his
`TriangleTilingPrimeLean`, commit `7880520e81b39e48af61ebf59548ccccfe2d8371`, Apache-2.0; used with his permission and citation).
Rows (map v46, v7 numbering; v9 numbering in brackets): I-T12.10 [v9 Thm 12.10] (NOT FORMALIZED), I-T11.18 [v9 Thm 11.11] (PARTIAL),
I-L11.16 (PARTIAL, `N <> 20`), and `N` not squarefree [v9 Thm 11.7].

New here: re-exports, and the comparison of the Lean table with the PRINTED table (transcribed from arXiv 1206.1974v9, Table 4;
identical in v7's table).

NOT here (named): no real tiling witnessing the hypotheses of these theorems is built in this file.  The corpus certificate of an
isosceles base-alpha `2 pi/3` tiling is the 2673-tiling (`G3CIso2673`, about 15 GB to build, over this lane's cap); the corpus
`gamma = 2 alpha` existence result `HerdtFamily.tileCount_1125` does not expose the target shape.  So non-vacuity is NOT verified.
-/

open Erdos634.Geometry EuclideanGeometry TriangleTiling

namespace Erdos634.Draft.Wk84B1

/-- The printed table of Theorem 12.10 (`N`, `(a, b, c)`, `(X, Y)`), transcribed from arXiv 1206.1974v9 (M. Beeson). -/
def printedTable : List (ℕ × (ℕ × ℕ × ℕ) × (ℕ × ℕ)) :=
  [(33, (5, 3, 7), (21, 33)), (37, (5, 16, 19), (76, 148)), (46, (7, 8, 13), (52, 92)), (65, (3, 5, 7), (35, 65)),
   (71, (39, 16, 49), (196, 284)), (74, (56, 9, 61), (183, 222)), (130, (16, 5, 19), (95, 130)),
   (132, (5, 3, 7), (42, 66)), (148, (5, 16, 19), (152, 296)), (154, (8, 7, 13), (91, 154)),
   (184, (7, 8, 13), (104, 184)), (193, (143, 25, 157), (785, 965))]

/-- M. Beeson's `TriangleTiling.table120` is exactly the printed table. -/
theorem table_eq_printed :
    table120 = printedTable.map (fun r => (r.1, r.2.1.1, r.2.1.2.1, r.2.1.2.2, r.2.2.1, r.2.2.2)) := by decide

variable {N : ℕ} (D : CongruentDissection N)

/-- **Theorem 12.10** (M. Beeson; `TriangleTiling.smallN120`, file TriangleTiling/Gamma120/SmallN.lean, commit
7880520e81b39e48af61ebf59548ccccfe2d8371): isosceles `ABC` with base angles `alpha` (`pts 0`, `pts 2`), tile with
`gamma = 2 pi/3`, `alpha` not a rational multiple of `pi`: `N >= 33`, and if `N <= 200` then after scaling
`(N, (a,b,c), (X,Y))` is a row of the printed table (`X` = side, `Y` = base). -/
theorem t12_10 (hγ : tileγ D = 2 * Real.pi / 3) (hirr : ¬ ∃ r : ℚ, tileα D = (r : ℝ) * Real.pi)
    (hA : ∠ (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) = tileα D)
    (hC : ∠ (D.target.pts 1) (D.target.pts 2) (D.target.pts 0) = tileα D) :
    33 ≤ N ∧ (N ≤ 200 → ∃ (κ : ℝ) (hκ : κ ≠ 0) (a b c X Y : ℕ),
      dist ((CongruentDissection.scale D κ hκ).model.pts 1) ((CongruentDissection.scale D κ hκ).model.pts 2) = a ∧
      dist ((CongruentDissection.scale D κ hκ).model.pts 2) ((CongruentDissection.scale D κ hκ).model.pts 0) = b ∧
      dist ((CongruentDissection.scale D κ hκ).model.pts 0) ((CongruentDissection.scale D κ hκ).model.pts 1) = c ∧
      dist ((CongruentDissection.scale D κ hκ).target.pts 0) ((CongruentDissection.scale D κ hκ).target.pts 1) = X ∧
      dist ((CongruentDissection.scale D κ hκ).target.pts 0) ((CongruentDissection.scale D κ hκ).target.pts 2) = Y ∧
      (N, (a, b, c), (X, Y)) ∈ printedTable) := by
  obtain ⟨h1, h2⟩ := smallN120 D hγ hirr hA hC
  refine ⟨h1, fun hN => ?_⟩
  obtain ⟨κ, hκ, a, b, c, X, Y, e1, e2, e3, e4, e5, hm⟩ := h2 hN
  refine ⟨κ, hκ, a, b, c, X, Y, e1, e2, e3, e4, e5, ?_⟩
  rw [table_eq_printed, List.mem_map] at hm
  obtain ⟨⟨n, ⟨a', b', c'⟩, X', Y'⟩, hr, he⟩ := hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
  exact hr

/-- **Theorem `N >= 45`** (M. Beeson; `TriangleTiling.N45`, file TriangleTiling/Isosceles/Scaling.lean, same commit):
isosceles `ABC` with base angles `alpha`, tile `(alpha, beta, 2 alpha)`, `alpha` not a rational multiple of `pi`. -/
theorem t11_18 (hγ : tileγ D = 2 * tileα D) (hirr : ¬ ∃ r : ℚ, tileα D = (r : ℝ) * Real.pi)
    (hA : ∠ (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) = tileα D)
    (hC : ∠ (D.target.pts 1) (D.target.pts 2) (D.target.pts 0) = tileα D) : 45 ≤ N :=
  N45 D hγ hirr hA hC

/-- Row I-L11.16 (`N <> 20` for the `(alpha, beta, 2 alpha)` tile), a corollary of M. Beeson's `N45`. -/
theorem l11_16 (hγ : tileγ D = 2 * tileα D) (hirr : ¬ ∃ r : ℚ, tileα D = (r : ℝ) * Real.pi)
    (hA : ∠ (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) = tileα D)
    (hC : ∠ (D.target.pts 1) (D.target.pts 2) (D.target.pts 0) = tileα D) : N ≠ 20 := by
  have := N45 D hγ hirr hA hC
  omega

/-- **`N` is not squarefree** (M. Beeson; `TriangleTiling.notsquarefree`, same file and commit). -/
theorem t11_7 (hγ : tileγ D = 2 * tileα D) (hirr : ¬ ∃ r : ℚ, tileα D = (r : ℝ) * Real.pi)
    (hA : ∠ (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) = tileα D)
    (hC : ∠ (D.target.pts 1) (D.target.pts 2) (D.target.pts 0) = tileα D) : ¬ Squarefree N :=
  notsquarefree D hγ hirr hA hC

/-- Negative control for the table: a row that is NOT printed (the 45-tile case) is not in the list. -/
theorem control_table : ¬ ∃ r ∈ printedTable, r.1 = 45 := by decide

end Erdos634.Draft.Wk84B1

#print axioms Erdos634.Draft.Wk84B1.t12_10
#print axioms Erdos634.Draft.Wk84B1.t11_18
#print axioms Erdos634.Draft.Wk84B1.l11_16
#print axioms Erdos634.Draft.Wk84B1.t11_7
#print axioms Erdos634.Draft.Wk84B1.table_eq_printed
