-- Draft/LaczFormalDCG19Ear46.lean -- STEP D4 (assembly): `exists_ear_or_diagonal`.  Every SimpleLoop on Fin (m+3), m ≥ 1 (>= 4 vertices), is, after rotation (lexicographically minimal vertex to index 0)
--   and possibly reversal (to make the ear triangle positively oriented), a loop P' with the SAME parity function `parF`, vertex 0 weakly leftmost, ear (v_{m+2}, v_0, v_1) positively oriented, and either
--   an EMPTY ear (ear_cut_theorem applies) or a deepest vertex t with `SplitHyp P' t` (the diagonal split with P1, P2, parF_split applies).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear45

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

theorem oriP_swap (a b c : Plane) : oriP c b a = - oriP a b c := by unfold oriP; ring

theorem exists_lexmin {m : ℕ} (P : SimpleLoop (m + 3)) :
    ∃ P1 : SimpleLoop (m + 3), (∀ x, parF P1.v x = parF P.v x) ∧
      ∀ j : Fin (m + 3), (P1.v 0) 0 < (P1.v j) 0 ∨ ((P1.v 0) 0 = (P1.v j) 0 ∧ (P1.v 0) 1 ≤ (P1.v j) 1) := by
  obtain ⟨i0, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun i : Fin (m + 3) => toLex (P.v i 0, P.v i 1)) ⟨0, Finset.mem_univ _⟩
  refine ⟨rotLoop P i0, fun x => parF_rot P i0 x, fun j => ?_⟩
  have := hmin (j + i0) (Finset.mem_univ _)
  rw [Prod.Lex.le_iff] at this
  show P.v (0 + i0) 0 < P.v (j + i0) 0 ∨ (P.v (0 + i0) 0 = P.v (j + i0) 0 ∧ P.v (0 + i0) 1 ≤ P.v (j + i0) 1)
  rw [zero_add]
  simpa using this

theorem exists_ear_or_diagonal {m : ℕ} (P : SimpleLoop (m + 3)) (hm : 1 ≤ m) :
    ∃ P' : SimpleLoop (m + 3), (∀ x, parF P'.v x = parF P.v x) ∧
      0 < oriP (VNL P' (m + 2)) (VNL P' 0) (VNL P' 1) ∧
      (∀ i : Fin (m + 3), (VNL P' 0) 0 ≤ (P'.v i) 0) ∧
      ((∀ t : ℕ, 2 ≤ t → t ≤ m + 1 → OutTri (VNL P' (m + 2)) (VNL P' 0) (VNL P' 1) (VNL P' t)) ∨ ∃ t, SplitHyp P' t) := by
  obtain ⟨P1, hP1, hlex⟩ := exists_lexmin P
  have hlexN : ∀ j : ℕ, j < m + 3 → (VNL P1 0) 0 < (VNL P1 j) 0 ∨ ((VNL P1 0) 0 = (VNL P1 j) 0 ∧ (VNL P1 0) 1 ≤ (VNL P1 j) 1) := by
    intro j _; exact hlex (j : Fin (m + 3))
  have hne := nondeg_lexmin P1 hm hlexN
  have hfin : ∀ (Q : SimpleLoop (m + 3)), (∀ x, parF Q.v x = parF P.v x) → 0 < oriP (VNL Q (m + 2)) (VNL Q 0) (VNL Q 1) →
      (∀ i : Fin (m + 3), (VNL Q 0) 0 ≤ (Q.v i) 0) →
      ∃ P' : SimpleLoop (m + 3), (∀ x, parF P'.v x = parF P.v x) ∧
        0 < oriP (VNL P' (m + 2)) (VNL P' 0) (VNL P' 1) ∧
        (∀ i : Fin (m + 3), (VNL P' 0) 0 ≤ (P'.v i) 0) ∧
        ((∀ t : ℕ, 2 ≤ t → t ≤ m + 1 → OutTri (VNL P' (m + 2)) (VNL P' 0) (VNL P' 1) (VNL P' t)) ∨ ∃ t, SplitHyp P' t) :=
    fun Q h1 h2 h3 => ⟨Q, h1, h2, h3, ear_or_split Q hm h2⟩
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
    refine hfin (revLoop P1) (fun x => (parF_rev P1 x).trans (hP1 x)) ?_ ?_
    · rw [e0, e1, e2, oriP_swap]; linarith
    · intro i
      rw [e0]
      have := hleft1 (-i)
      exact this
  · exact hfin P1 hP1 hpos hleft1

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.exists_ear_or_diagonal
