import Erdos634.Draft.BeesonFan8Hnob
import Erdos634.SideWall

/-!
# SpokeLabels 8, part 9: `hnob`, corner case (uses printed hypothesis (v))

NOTE, UNAUDITED.  Credit: Beeson-Rosu Lemma 31 Case 1c, Beeson, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

Printed hypothesis (v) of Lemma 31 ("the side AC is not a single tile edge") IS a genuine extra hypothesis of the printed lemma (listed as (v) in the statement; it is
used only in Case 1c, and in Section 11 it is supplied by the context of Lemma 34/36).  Formal form here:
`NotSingleEdge D k := no tile has two consecutive vertices equal to the two corners A = pts k, C = pts (k+1) of side k`.

`hnob_corner_false`: `P`, `Q` distinct vertices of the target on the side-`k` line, both corners, vertices `pts (j+1)`, `pts j` of the tile `i₁` (`Q = pts (k₁+2)`, `P = pts k₁`):
then side `k` is a single tile edge, against (v).
-/

open Erdos634.Geometry Erdos634.SideWall

namespace Erdos634.Draft.BeesonFan

variable {N : ℕ}

/-- printed (v) -/
def NotSingleEdge (D : Dissection N) (k : Fin 3) : Prop :=
  ∀ i j, ¬ (((D.tile i).pts j = D.target.pts k ∧ (D.tile i).pts (j + 1) = D.target.pts (k + 1)) ∨
            ((D.tile i).pts j = D.target.pts (k + 1) ∧ (D.tile i).pts (j + 1) = D.target.pts k))

theorem wallFun_pts (T : Tri) (k j : Fin 3) : wallFun T k (T.pts j) = if k + 2 = j then -1 else 0 := by
  show -(T.basis.coord (k + 2) (T.pts j)) = _
  have e1 : T.basis.coord (k + 2) (T.pts (k + 2)) = 1 := T.basis.coord_apply_eq (k + 2)
  have e2 : ¬ k + 2 = j → T.basis.coord (k + 2) (T.pts j) = 0 := fun h => T.basis.coord_apply_ne h
  by_cases h : k + 2 = j
  · subst h; rw [if_pos rfl, e1]
  · rw [if_neg h, e2 h]; simp

theorem hnob_corner_false (D : Dissection N) (k : Fin 3) (hv5 : NotSingleEdge D k) (i₁ : Fin N) (k₁ : Fin 3)
    (hP0 : wallFun D.target k ((D.tile i₁).pts k₁) = 0) (hQ0 : wallFun D.target k ((D.tile i₁).pts (k₁ + 2)) = 0)
    (hPc : (D.tile i₁).pts k₁ ∈ Set.range D.target.pts) (hQc : (D.tile i₁).pts (k₁ + 2) ∈ Set.range D.target.pts)
    (hPQ : (D.tile i₁).pts k₁ ≠ (D.tile i₁).pts (k₁ + 2)) : False := by
  obtain ⟨jP, hjP⟩ := hPc
  obtain ⟨jQ, hjQ⟩ := hQc
  rw [← hjP, wallFun_pts] at hP0
  rw [← hjQ, wallFun_pts] at hQ0
  have hcase : ∀ k j : Fin 3, (if k + 2 = j then (-1 : ℝ) else 0) = 0 → j = k ∨ j = k + 1 := by
    intro k j; fin_cases k <;> fin_cases j <;> simp <;> decide
  have a := hcase k jP hP0
  have b := hcase k jQ hQ0
  have hne : jP ≠ jQ := fun h => hPQ (by rw [← hjP, ← hjQ, h])
  have e' : ∀ x : Fin 3, x + 2 + 1 = x := by decide
  have e := e' k₁
  apply hv5 i₁ (k₁ + 2)
  rw [e]
  rcases a with a | a <;> rcases b with b | b
  · exact absurd (a.trans b.symm) hne
  · right; exact ⟨by rw [← hjQ, b], by rw [← hjP, a]⟩
  · left; exact ⟨by rw [← hjQ, b], by rw [← hjP, a]⟩
  · exact absurd (a.trans b.symm) hne

end Erdos634.Draft.BeesonFan

#print axioms Erdos634.Draft.BeesonFan.hnob_corner_false
