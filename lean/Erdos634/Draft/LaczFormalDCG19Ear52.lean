-- Draft/LaczFormalDCG19Ear52.lean -- `exists_ear_or_diagonal_lex`: Ear46's `exists_ear_or_diagonal` with the extra conclusion that vertex 0 is LEXICOGRAPHICALLY minimal (needed for the orientation lemma `lexmin_windP`).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear46
import Erdos634.Draft.LaczFormalDCG19Ear51

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

theorem exists_ear_or_diagonal_lex {m : ℕ} (P : SimpleLoop (m + 3)) (hm : 1 ≤ m) :
    ∃ P' : SimpleLoop (m + 3), (∀ x, parF P'.v x = parF P.v x) ∧
      0 < oriP (VNL P' (m + 2)) (VNL P' 0) (VNL P' 1) ∧
      (∀ i : Fin (m + 3), (VNL P' 0) 0 ≤ (P'.v i) 0) ∧
      (∀ j : ℕ, j < m + 3 → (VNL P' 0) 0 < (VNL P' j) 0 ∨ ((VNL P' 0) 0 = (VNL P' j) 0 ∧ (VNL P' 0) 1 ≤ (VNL P' j) 1)) ∧
      ((∀ t : ℕ, 2 ≤ t → t ≤ m + 1 → OutTri (VNL P' (m + 2)) (VNL P' 0) (VNL P' 1) (VNL P' t)) ∨ ∃ t, SplitHyp P' t) := by
  obtain ⟨P1, hP1, hlex⟩ := exists_lexmin P
  have hlexN : ∀ j : ℕ, j < m + 3 → (VNL P1 0) 0 < (VNL P1 j) 0 ∨ ((VNL P1 0) 0 = (VNL P1 j) 0 ∧ (VNL P1 0) 1 ≤ (VNL P1 j) 1) := by
    intro j _; exact hlex (j : Fin (m + 3))
  have hne := nondeg_lexmin P1 hm hlexN
  have hfin : ∀ (Q : SimpleLoop (m + 3)), (∀ x, parF Q.v x = parF P.v x) → 0 < oriP (VNL Q (m + 2)) (VNL Q 0) (VNL Q 1) →
      (∀ i : Fin (m + 3), (VNL Q 0) 0 ≤ (Q.v i) 0) →
      (∀ j : ℕ, j < m + 3 → (VNL Q 0) 0 < (VNL Q j) 0 ∨ ((VNL Q 0) 0 = (VNL Q j) 0 ∧ (VNL Q 0) 1 ≤ (VNL Q j) 1)) →
      ∃ P' : SimpleLoop (m + 3), (∀ x, parF P'.v x = parF P.v x) ∧
        0 < oriP (VNL P' (m + 2)) (VNL P' 0) (VNL P' 1) ∧
        (∀ i : Fin (m + 3), (VNL P' 0) 0 ≤ (P'.v i) 0) ∧
        (∀ j : ℕ, j < m + 3 → (VNL P' 0) 0 < (VNL P' j) 0 ∨ ((VNL P' 0) 0 = (VNL P' j) 0 ∧ (VNL P' 0) 1 ≤ (VNL P' j) 1)) ∧
        ((∀ t : ℕ, 2 ≤ t → t ≤ m + 1 → OutTri (VNL P' (m + 2)) (VNL P' 0) (VNL P' 1) (VNL P' t)) ∨ ∃ t, SplitHyp P' t) :=
    fun Q h1 h2 h3 h4 => ⟨Q, h1, h2, h3, h4, ear_or_split Q hm h2⟩
  have hleft1 : ∀ i : Fin (m + 3), (VNL P1 0) 0 ≤ (P1.v i) 0 := by
    intro i; rcases hlex i with h | ⟨h, _⟩
    · have : VNL P1 0 = P1.v 0 := VN_zeroL P1
      rw [this]; exact h.le
    · have : VNL P1 0 = P1.v 0 := VN_zeroL P1
      rw [this]; exact h.le
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · -- reverse
    have hk : ((m + 2 : ℕ) : Fin (m + 3)) + 1 = 0 := by rw [← Nat.cast_succ]; exact Fin.natCast_self (m + 3)
    have n1 : -(1 : Fin (m + 3)) = ((m + 2 : ℕ) : Fin (m + 3)) := (eq_neg_of_add_eq_zero_left hk).symm
    have n2 : -((m + 2 : ℕ) : Fin (m + 3)) = 1 := by rw [eq_neg_of_add_eq_zero_left hk]; simp
    have e0 : VNL (revLoop P1) 0 = VNL P1 0 := by
      unfold VNL revLoop; simp
    have e1 : VNL (revLoop P1) 1 = VNL P1 (m + 2) := by
      unfold VNL revLoop
      show P1.v (-((1 : ℕ) : Fin (m + 3))) = P1.v ((m + 2 : ℕ) : Fin (m + 3))
      rw [Nat.cast_one, n1]
    have e2 : VNL (revLoop P1) (m + 2) = VNL P1 1 := by
      unfold VNL revLoop
      show P1.v (-((m + 2 : ℕ) : Fin (m + 3))) = P1.v ((1 : ℕ) : Fin (m + 3))
      rw [n2, Nat.cast_one]
    refine hfin (revLoop P1) (fun x => (parF_rev P1 x).trans (hP1 x)) ?_ ?_ ?_
    · rw [e0, e1, e2, oriP_swap]; linarith
    · intro i
      rw [e0]
      have := hleft1 (-i)
      exact this
    · intro j hj
      rw [e0]
      have e3 : VNL (revLoop P1) j = P1.v (-(j : Fin (m + 3))) := by unfold VNL revLoop; rfl
      rw [e3]
      have := hlex (-(j : Fin (m + 3)))
      have e4 : VNL P1 0 = P1.v 0 := VN_zeroL P1
      rw [e4]; exact this
  · exact hfin P1 hP1 hpos hleft1 hlexN

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.exists_ear_or_diagonal_lex
