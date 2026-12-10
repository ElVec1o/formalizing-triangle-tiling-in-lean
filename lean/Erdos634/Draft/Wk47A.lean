import Mathlib
import Erdos634.Draft.Wk41A
import Erdos634.Draft.Wk25ShoeW01
import Erdos634.Draft.Wk25CollarFinal

/-!
# Wk47A: a convex vertex of a positively oriented simple loop: the lexicographically least vertex turns left (2026-11-26)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 14, second half: "let V be a vertex of P with a convex angle"), Beeson-Zhang (corpus: `Wk25ShoeW01.W01_of_shoe_pos`, `Wk25W01Aux.lex_ear_pos`).

* `LexMin P j`: `P.v j` is lexicographically least among the vertices.
* `exists_lexmin`: every loop has a lexicographically least vertex.
* `lexmin_turn_pos` (atom (a)): for a `SimpleLoop (m+3)` with `0 < shoe`, at EVERY lexicographically least vertex `v j` the turn is a left turn,
  `0 < oriP (v (j-1)) (v j) (v (j+1))`.  Printed form: "a polygon has a convex vertex" (the print uses it silently).
* `exists_convex_vertex`: so a positively oriented simple loop has a vertex with `0 < oriP`.
Proof: normalise by `rotLoop` (the lexicographic minimum to index 0), `W01_of_shoe_pos` (the Jordan-type orientation fact, ear induction of the corpus), `lex_ear_pos`.
-/

namespace Erdos634.Draft.Wk47A

open scoped Classical Fin.NatCast
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E
open Erdos634.Draft.Wk25Shoe (shoe)
open Erdos634.Draft.Wk25W01Aux Erdos634.Draft.Wk25ShoeW01
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

/-- `P.v j` is the lexicographically least vertex -/
def LexMin {n : ℕ} [NeZero n] (P : SimpleLoop n) (j : Fin n) : Prop :=
  ∀ i, (P.v j) 0 < (P.v i) 0 ∨ ((P.v j) 0 = (P.v i) 0 ∧ (P.v j) 1 ≤ (P.v i) 1)

theorem exists_lexmin {n : ℕ} [NeZero n] (P : SimpleLoop n) : ∃ j, LexMin P j := by
  obtain ⟨i0, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun i : Fin n => toLex (P.v i 0, P.v i 1)) ⟨0, Finset.mem_univ _⟩
  refine ⟨i0, fun j => ?_⟩
  have := hmin j (Finset.mem_univ _)
  rw [Prod.Lex.le_iff] at this
  simpa using this

theorem lexmin_turn_pos {m : ℕ} (P : SimpleLoop (m + 3)) (hs : 0 < shoe P.v) (j : Fin (m + 3)) (hj : LexMin P j) :
    0 < oriP (P.v (j - 1)) (P.v j) (P.v (j + 1)) := by
  have hinj : Function.Injective P.v := Erdos634.Draft.Wk41A.inj_of_shoe_pos P hs
  have hW : W01 P.v := W01_of_shoe_pos (by omega) P hinj hs
  set P0 := rotLoop P j with hP0
  have hinj0 : Function.Injective P0.v := fun a b h => add_right_cancel (hinj h)
  have hW0 : W01 P0.v := by
    intro z hz
    rw [edgeSetP_rot] at hz
    rw [windP_rot]
    exact hW z hz
  have hlexF : ∀ i : Fin (m + 3), (P0.v 0) 0 < (P0.v i) 0 ∨ ((P0.v 0) 0 = (P0.v i) 0 ∧ (P0.v 0) 1 ≤ (P0.v i) 1) := by
    intro i
    have := hj (i + j)
    show P.v (0 + j) 0 < P.v (i + j) 0 ∨ (P.v (0 + j) 0 = P.v (i + j) 0 ∧ P.v (0 + j) 1 ≤ P.v (i + j) 1)
    rw [zero_add]
    exact this
  have hlexN : ∀ i : ℕ, i < m + 3 → (VNL P0 0) 0 < (VNL P0 i) 0 ∨ ((VNL P0 0) 0 = (VNL P0 i) 0 ∧ (VNL P0 0) 1 ≤ (VNL P0 i) 1) := by
    intro i _
    have h := hlexF (i : Fin (m + 3))
    exact h
  have hA := lex_ear_pos P0 hinj0 hW0 hlexN
  have hA' := hAP P0 hA
  have e1 : (0 - 1 + j : Fin (m + 3)) = j - 1 := by abel
  have e2 : (0 + 1 + j : Fin (m + 3)) = j + 1 := by abel
  have e3 : (0 + j : Fin (m + 3)) = j := by abel
  have h3 : oriP (P.v (0 - 1 + j)) (P.v (0 + j)) (P.v (0 + 1 + j)) = oriP (P.v (j - 1)) (P.v j) (P.v (j + 1)) := by
    rw [e1, e2, e3]
  rw [← h3]
  exact hA'

theorem exists_convex_vertex {m : ℕ} (P : SimpleLoop (m + 3)) (hs : 0 < shoe P.v) :
    ∃ j : Fin (m + 3), LexMin P j ∧ 0 < oriP (P.v (j - 1)) (P.v j) (P.v (j + 1)) := by
  obtain ⟨j, hj⟩ := exists_lexmin P
  exact ⟨j, hj, lexmin_turn_pos P hs j hj⟩

end Erdos634.Draft.Wk47A

#print axioms Erdos634.Draft.Wk47A.exists_lexmin
#print axioms Erdos634.Draft.Wk47A.lexmin_turn_pos
#print axioms Erdos634.Draft.Wk47A.exists_convex_vertex
