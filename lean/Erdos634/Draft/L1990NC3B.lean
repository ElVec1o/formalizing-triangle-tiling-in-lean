import Mathlib
import Erdos634.Draft.LaczFormalDCG19Ear95
import Erdos634.Draft.L1990NC3A

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 1 -- non-convex part NC3-B: normalization keeping the edge set

NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
Copy of `exists_ear_or_diagonal_reg2` (Ear92) with the extra conclusion `edgeSetP P'.v = edgeSetP P.v`.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4
open Fin.NatCast
open Erdos634.Draft.LaczFormal.WN (windP wind turnSum angStep edgeSetP edgeSet)

namespace Erdos634.Draft.LaczFormal4E

theorem exists_lexmin_reg3 {m : ℕ} (P : SimpleLoop (m + 3)) :
    ∃ P1 : SimpleLoop (m + 3), edgeSetP P1.v = edgeSetP P.v ∧ (∀ x, parF P1.v x = parF P.v x) ∧ loopRegion P1 = loopRegion P ∧ Set.range P1.v = Set.range P.v ∧ (Function.Injective P.v → Function.Injective P1.v) ∧
      ∀ j : Fin (m + 3), (P1.v 0) 0 < (P1.v j) 0 ∨ ((P1.v 0) 0 = (P1.v j) 0 ∧ (P1.v 0) 1 ≤ (P1.v j) 1) := by
  obtain ⟨i0, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun i : Fin (m + 3) => toLex (P.v i 0, P.v i 1)) ⟨0, Finset.mem_univ _⟩
  refine ⟨rotLoop P i0, edgeSetP_rot P i0, fun x => parF_rot P i0 x, loopRegion_rot P i0, ?_, fun h a b hab => ?_, fun j => ?_⟩
  · ext x; constructor
    · rintro ⟨i, rfl⟩; exact ⟨i + i0, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨i - i0, by show P.v (i - i0 + i0) = P.v i; simp⟩
  · have := h (show P.v (a + i0) = P.v (b + i0) from hab)
    exact add_right_cancel this
  · have := hmin (j + i0) (Finset.mem_univ _)
    rw [Prod.Lex.le_iff] at this
    show P.v (0 + i0) 0 < P.v (j + i0) 0 ∨ (P.v (0 + i0) 0 = P.v (j + i0) 0 ∧ P.v (0 + i0) 1 ≤ P.v (j + i0) 1)
    rw [zero_add]
    simpa using this

theorem exists_ear_or_diagonal_reg3 {m : ℕ} (P : SimpleLoop (m + 3)) (hm : 1 ≤ m) :
    ∃ P' : SimpleLoop (m + 3), edgeSetP P'.v = edgeSetP P.v ∧ Set.range P'.v = Set.range P.v ∧ loopRegion P' = loopRegion P ∧ (Function.Injective P.v → Function.Injective P'.v) ∧ (∀ x, parF P'.v x = parF P.v x) ∧
      0 < oriP (VNL P' (m + 2)) (VNL P' 0) (VNL P' 1) ∧
      (∀ i : Fin (m + 3), (VNL P' 0) 0 ≤ (P'.v i) 0) ∧
      (∀ j : ℕ, j < m + 3 → (VNL P' 0) 0 < (VNL P' j) 0 ∨ ((VNL P' 0) 0 = (VNL P' j) 0 ∧ (VNL P' 0) 1 ≤ (VNL P' j) 1)) ∧
      ((∀ t : ℕ, 2 ≤ t → t ≤ m + 1 → OutTri (VNL P' (m + 2)) (VNL P' 0) (VNL P' 1) (VNL P' t)) ∨ ∃ t, SplitHyp P' t) := by
  obtain ⟨P1, hE1, hP1, hreg1, hrg1, hinj1, hlex⟩ := exists_lexmin_reg3 P
  have hlexN : ∀ j : ℕ, j < m + 3 → (VNL P1 0) 0 < (VNL P1 j) 0 ∨ ((VNL P1 0) 0 = (VNL P1 j) 0 ∧ (VNL P1 0) 1 ≤ (VNL P1 j) 1) := by
    intro j _; exact hlex (j : Fin (m + 3))
  have hne := nondeg_lexmin P1 hm hlexN
  have hfin : ∀ (Q : SimpleLoop (m + 3)), edgeSetP Q.v = edgeSetP P.v → (∀ x, parF Q.v x = parF P.v x) → loopRegion Q = loopRegion P → Set.range Q.v = Set.range P.v →
      (Function.Injective P.v → Function.Injective Q.v) → 0 < oriP (VNL Q (m + 2)) (VNL Q 0) (VNL Q 1) →
      (∀ i : Fin (m + 3), (VNL Q 0) 0 ≤ (Q.v i) 0) →
      (∀ j : ℕ, j < m + 3 → (VNL Q 0) 0 < (VNL Q j) 0 ∨ ((VNL Q 0) 0 = (VNL Q j) 0 ∧ (VNL Q 0) 1 ≤ (VNL Q j) 1)) →
      ∃ P' : SimpleLoop (m + 3), edgeSetP P'.v = edgeSetP P.v ∧ Set.range P'.v = Set.range P.v ∧ loopRegion P' = loopRegion P ∧ (Function.Injective P.v → Function.Injective P'.v) ∧ (∀ x, parF P'.v x = parF P.v x) ∧
        0 < oriP (VNL P' (m + 2)) (VNL P' 0) (VNL P' 1) ∧
        (∀ i : Fin (m + 3), (VNL P' 0) 0 ≤ (P'.v i) 0) ∧
        (∀ j : ℕ, j < m + 3 → (VNL P' 0) 0 < (VNL P' j) 0 ∨ ((VNL P' 0) 0 = (VNL P' j) 0 ∧ (VNL P' 0) 1 ≤ (VNL P' j) 1)) ∧
        ((∀ t : ℕ, 2 ≤ t → t ≤ m + 1 → OutTri (VNL P' (m + 2)) (VNL P' 0) (VNL P' 1) (VNL P' t)) ∨ ∃ t, SplitHyp P' t) :=
    fun Q hEQ h1 hreg hrg hinj h2 h3 h4 => ⟨Q, hEQ, hrg, hreg, hinj, h1, h2, h3, h4, ear_or_split Q hm h2⟩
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
    refine hfin (revLoop P1) (by rw [edgeSetP_rev]; exact hE1) (fun x => (parF_rev P1 x).trans (hP1 x)) ((loopRegion_rev P1).trans hreg1) (by
      refine Eq.trans ?_ hrg1
      ext x; constructor
      · rintro ⟨i, rfl⟩; exact ⟨-i, rfl⟩
      · rintro ⟨j, rfl⟩; exact ⟨-j, by show P1.v (-(-j)) = P1.v j; simp⟩) (fun h a b hab => by
      have := hinj1 h (show P1.v (-a) = P1.v (-b) from hab)
      exact neg_injective this) ?_ ?_ ?_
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
  · exact hfin P1 hE1 hP1 hreg1 hrg1 hinj1 hpos hleft1 hlexN

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.exists_ear_or_diagonal_reg3
