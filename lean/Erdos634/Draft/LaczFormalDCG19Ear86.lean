-- Draft/LaczFormalDCG19Ear86.lean -- H2 (diagonal, part 3): edge-set relations of the split (`dsplit_e1/e2/e3`, `dsplit_d1`), `d_inter_edgeP` (the diagonal meets the edges of P only at its endpoints),
--   `edge1_inter_edge2` (edges of P1 and of P2 meet only on the diagonal).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear85

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

namespace Erdos634.Draft.LaczFormal4E

section
variable {m : ℕ} {P : SimpleLoop (m + 3)} {t : ℕ} (H : SplitHyp P t) (r : ℕ) (hr : t + r = m + 3)
include H hr

theorem dsplit_e1 (z : Plane) (hz : z ∈ edgeSetP (P1 H).v) : z ∈ edgeSetP P.v ∪ segment ℝ (VNL P 0) (VNL P t) := by
  have ht1 := H.ht1
  have ht2 := H.ht2
  rcases (edgeP1_mem H z).mp hz with ⟨i, hi, h⟩ | h
  · left; exact (edgeP_mem P z).mpr ⟨i, by omega, h⟩
  · right; exact h

theorem dsplit_e2 (z : Plane) (hz : z ∈ edgeSetP (P2 H r hr).v) : z ∈ edgeSetP P.v ∪ segment ℝ (VNL P 0) (VNL P t) := by
  rcases (edgeP2_mem H r hr z).mp hz with ⟨i, _, hi, h⟩ | h
  · left; exact (edgeP_mem P z).mpr ⟨i, hi, h⟩
  · right; exact h

theorem dsplit_e3 (z : Plane) (hz : z ∈ edgeSetP P.v) : z ∈ edgeSetP (P1 H).v ∨ z ∈ edgeSetP (P2 H r hr).v := by
  obtain ⟨i, hi, h⟩ := (edgeP_mem P z).mp hz
  by_cases hit : i < t
  · left; exact (edgeP1_mem H z).mpr (Or.inl ⟨i, hit, h⟩)
  · right; exact (edgeP2_mem H r hr z).mpr (Or.inl ⟨i, by omega, hi, h⟩)

theorem dsplit_d1 (z : Plane) (hz : z ∈ segment ℝ (VNL P 0) (VNL P t)) : z ∈ edgeSetP (P1 H).v ∧ z ∈ edgeSetP (P2 H r hr).v :=
  ⟨(edgeP1_mem H z).mpr (Or.inr hz), (edgeP2_mem H r hr z).mpr (Or.inr hz)⟩

theorem d_inter_edgeP (z : Plane) (hzd : z ∈ segment ℝ (VNL P 0) (VNL P t)) (hz : z ∈ edgeSetP P.v) :
    z = VNL P 0 ∨ z = VNL P t := by
  have ht1 := H.ht1
  have ht2 := H.ht2
  obtain ⟨i, hi, h⟩ := (edgeP_mem P z).mp hz
  by_cases h0 : i = 0
  · subst h0; left
    exact diag_first P t H.xpos.2 z h hzd
  by_cases hl : i = m + 2
  · subst hl; left
    have e : VNL P (m + 2 + 1) = VNL P 0 := by rw [show m + 2 + 1 = m + 3 from rfl, VNL_m3]
    rw [e] at h
    exact diag_last P t H.xpos.1 z h hzd
  · right
    exact H.dI i (by omega) (by omega) z h hzd

theorem edge1_inter_edge2 (z : Plane) (h1 : z ∈ edgeSetP (P1 H).v) (h2 : z ∈ edgeSetP (P2 H r hr).v) :
    z ∈ segment ℝ (VNL P 0) (VNL P t) := by
  have ht1 := H.ht1
  have ht2 := H.ht2
  rcases (edgeP1_mem H z).mp h1 with ⟨i, hit, hi⟩ | hd
  · rcases (edgeP2_mem H r hr z).mp h2 with ⟨j, htj, hj, hjz⟩ | hd
    · -- two distinct edges of P
      have hij : (i : Fin (m + 3)) ≠ (j : Fin (m + 3)) := by
        intro h
        have := congrArg Fin.val h
        rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
        omega
      have hi' : z ∈ segment ℝ (P.v (i : Fin (m + 3))) (P.v ((i : Fin (m + 3)) + 1)) := by
        have : P.v (i : Fin (m + 3)) = VNL P i := rfl
        have h2' : P.v ((i : Fin (m + 3)) + 1) = VNL P (i + 1) := by unfold VNL; rw [Nat.cast_succ]
        rw [this, h2']; exact hi
      have hj' : z ∈ segment ℝ (P.v (j : Fin (m + 3))) (P.v ((j : Fin (m + 3)) + 1)) := by
        have : P.v (j : Fin (m + 3)) = VNL P j := rfl
        have h2' : P.v ((j : Fin (m + 3)) + 1) = VNL P (j + 1) := by unfold VNL; rw [Nat.cast_succ]
        rw [this, h2']; exact hjz
      obtain ⟨hA, hB⟩ := simplePolyP_of_loop P _ _ hij z ⟨hi', hj'⟩
      have key : ∀ a b : ℕ, a ≤ m + 3 → b ≤ m + 3 → z = VNL P a → z = VNL P b →
          (if a = m + 3 then 0 else a) = (if b = m + 3 then 0 else b) := by
        intro a b ha hb h1 h2
        have hga : VNL P a = VNL P (if a = m + 3 then 0 else a) := by
          by_cases haa : a = m + 3
          · rw [if_pos haa, haa, VNL_m3]
          · rw [if_neg haa]
        have hgb : VNL P b = VNL P (if b = m + 3 then 0 else b) := by
          by_cases hbb : b = m + 3
          · rw [if_pos hbb, hbb, VNL_m3]
          · rw [if_neg hbb]
        have h3 : VNL P (if a = m + 3 then 0 else a) = VNL P (if b = m + 3 then 0 else b) := by
          rw [← hga, ← hgb, ← h1, ← h2]
        exact VNL_inj P H.hm _ _ (by split_ifs <;> omega) (by split_ifs <;> omega) h3
      have hvi : z = VNL P i ∨ z = VNL P (i + 1) := by
        have e0 : P.v (i : Fin (m + 3)) = VNL P i := rfl
        have e1' : P.v ((i : Fin (m + 3)) + 1) = VNL P (i + 1) := by unfold VNL; rw [Nat.cast_succ]
        rw [e0, e1'] at hA; exact hA
      have hvj : z = VNL P j ∨ z = VNL P (j + 1) := by
        have e0 : P.v (j : Fin (m + 3)) = VNL P j := rfl
        have e1' : P.v ((j : Fin (m + 3)) + 1) = VNL P (j + 1) := by unfold VNL; rw [Nat.cast_succ]
        rw [e0, e1'] at hB; exact hB
      have fin : z = VNL P 0 ∨ z = VNL P t := by
        rcases hvi with h | h <;> rcases hvj with h' | h'
        · have := key i j (by omega) (by omega) h h'
          exfalso; split_ifs at this <;> omega
        · have := key i (j + 1) (by omega) (by omega) h h'
          by_cases hjj : j + 1 = m + 3
          · left
            rw [if_pos hjj] at this
            have hi0 : i = 0 := by split_ifs at this <;> omega
            rw [h, hi0]
          · exfalso; rw [if_neg hjj] at this; split_ifs at this <;> omega
        · have := key (i + 1) j (by omega) (by omega) h h'
          right
          have hit' : i + 1 = t := by split_ifs at this <;> omega
          rw [h, hit']
        · have := key (i + 1) (j + 1) (by omega) (by omega) h h'
          exfalso; split_ifs at this <;> omega
      rcases fin with h | h
      · rw [h]; exact left_mem_segment ℝ _ _
      · rw [h]; exact right_mem_segment ℝ _ _
    · exact hd
  · exact hd

end

end Erdos634.Draft.LaczFormal4E
