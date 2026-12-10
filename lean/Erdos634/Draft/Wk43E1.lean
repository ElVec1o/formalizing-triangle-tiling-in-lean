import Erdos634.Draft.Wk43D1
import Erdos634.Draft.Wk43A

/-!
# Wk43E1: unit cells inside an integer half-plane region; the floor cell of a strict point (DCG 48 (2012), Theorem 2.1 (viii) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 336: "A can be decomposed into congruent regular triangles").

For integer data `(A, B, C)` with `(A, B) in D6`, the half-plane is `C <= A q - B p` (`p, q` skew coordinates).
* `cellOK_form`: if the three vertices of a cell satisfy it, so does every point of the cell.
* `cell_lip`: for `x` in a cell and any vertex `v` of it, `L(x) - L(v) <= 1` (every one of the six forms is `<= 1` on a unit edge).
* `strict_form`: if `x` in the cell satisfies `C < L(x)` strictly, every vertex satisfies `C <= L(v)`.
* `floor_cell`: every point `(p, q)` lies in the cell `(t, floor p, floor q)`, `t` the up/down type given by the fractional parts.
-/

open Erdos634.Geometry Erdos634.CertCoord

namespace Erdos634.Draft.Wk43

theorem D6_cases {A B : ℤ} (h : (A, B) ∈ D6) :
    (A = 1 ∧ B = 0) ∨ (A = 0 ∧ B = 1) ∨ (A = -1 ∧ B = 1) ∨ (A = -1 ∧ B = 0) ∨ (A = 0 ∧ B = -1) ∨ (A = 1 ∧ B = -1) := by
  simpa [D6] using h

theorem cv_false (a b : ℤ) : ((cvert false a b 0).1 : ℝ) = a ∧ ((cvert false a b 0).2 : ℝ) = b ∧
    ((cvert false a b 1).1 : ℝ) = a + 1 ∧ ((cvert false a b 1).2 : ℝ) = b ∧
    ((cvert false a b 2).1 : ℝ) = a ∧ ((cvert false a b 2).2 : ℝ) = b + 1 := by
  simp [cvert]

theorem cv_true (a b : ℤ) : ((cvert true a b 0).1 : ℝ) = a + 1 ∧ ((cvert true a b 0).2 : ℝ) = b ∧
    ((cvert true a b 1).1 : ℝ) = a + 1 ∧ ((cvert true a b 1).2 : ℝ) = b + 1 ∧
    ((cvert true a b 2).1 : ℝ) = a ∧ ((cvert true a b 2).2 : ℝ) = b + 1 := by
  simp [cvert]

theorem fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide

theorem cellOK_form (A B C : ℤ) (hAB : (A, B) ∈ D6) (t : Bool) (a0 b0 : ℤ) (p q : ℝ)
    (hok : ∀ k : Fin 3, C ≤ A * (cvert t a0 b0 k).2 - B * (cvert t a0 b0 k).1) (hc : cellIneq t a0 b0 p q) :
    (C : ℝ) ≤ A * q - B * p := by
  have r : ∀ k : Fin 3, (C : ℝ) ≤ (A : ℝ) * ((cvert t a0 b0 k).2 : ℝ) - (B : ℝ) * ((cvert t a0 b0 k).1 : ℝ) := by
    intro k; exact_mod_cast hok k
  have r0 := r 0
  have r1 := r 1
  have r2 := r 2
  rcases D6_cases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases t
  all_goals first
    | (obtain ⟨c01, c02, c11, c12, c21, c22⟩ := cv_false a0 b0; simp only [cellIneq] at hc; push_cast at r0 r1 r2 ⊢
       linarith [hc.1, hc.2.1, hc.2.2])
    | (obtain ⟨c01, c02, c11, c12, c21, c22⟩ := cv_true a0 b0; simp only [cellIneq] at hc; push_cast at r0 r1 r2 ⊢
       linarith [hc.1, hc.2.1, hc.2.2])

theorem cell_lip (A B : ℤ) (hAB : (A, B) ∈ D6) (t : Bool) (a0 b0 : ℤ) (p q : ℝ) (hc : cellIneq t a0 b0 p q) (k : Fin 3) :
    ((A : ℝ) * q - (B : ℝ) * p) - ((A : ℝ) * ((cvert t a0 b0 k).2 : ℝ) - (B : ℝ) * ((cvert t a0 b0 k).1 : ℝ)) ≤ 1 := by
  rcases D6_cases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases t <;>
  rcases fin3_cases k with rfl | rfl | rfl
  all_goals first
    | (obtain ⟨c01, c02, c11, c12, c21, c22⟩ := cv_false a0 b0; simp only [cellIneq] at hc; push_cast
       linarith [hc.1, hc.2.1, hc.2.2])
    | (obtain ⟨c01, c02, c11, c12, c21, c22⟩ := cv_true a0 b0; simp only [cellIneq] at hc; push_cast
       linarith [hc.1, hc.2.1, hc.2.2])

theorem strict_form (A B C : ℤ) (hAB : (A, B) ∈ D6) (t : Bool) (a0 b0 : ℤ) (p q : ℝ) (hc : cellIneq t a0 b0 p q)
    (hs : (C : ℝ) < A * q - B * p) (k : Fin 3) : C ≤ A * (cvert t a0 b0 k).2 - B * (cvert t a0 b0 k).1 := by
  have h := cell_lip A B hAB t a0 b0 p q hc k
  have h2 : (C : ℝ) < 1 + ((A * (cvert t a0 b0 k).2 - B * (cvert t a0 b0 k).1 : ℤ) : ℝ) := by
    push_cast; linarith
  have h3 : C < 1 + (A * (cvert t a0 b0 k).2 - B * (cvert t a0 b0 k).1) := by exact_mod_cast h2
  omega

theorem floor_cell (p q : ℝ) : ∃ (t : Bool), cellIneq t ⌊p⌋ ⌊q⌋ p q := by
  have h1 := Int.floor_le p
  have h2 := Int.lt_floor_add_one p
  have h3 := Int.floor_le q
  have h4 := Int.lt_floor_add_one q
  by_cases h : p + q ≤ (⌊p⌋ : ℝ) + ⌊q⌋ + 1
  · exact ⟨false, h1, h3, h⟩
  · exact ⟨true, by linarith, by linarith, by linarith⟩

end Erdos634.Draft.Wk43

#print axioms Erdos634.Draft.Wk43.cellOK_form
#print axioms Erdos634.Draft.Wk43.strict_form
#print axioms Erdos634.Draft.Wk43.floor_cell
