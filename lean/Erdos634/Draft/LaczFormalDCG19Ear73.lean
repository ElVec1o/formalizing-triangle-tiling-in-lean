-- Draft/LaczFormalDCG19Ear73.lean -- `normalize_ccw` (any m ≥ 0, injective vertices): rotation (+ reversal) of a SimpleLoop giving a ccw ear at the lexicographically minimal vertex 0, preserving loopRegion.
--   Variant of Ear72 (no empty-ear/split dichotomy, no m ≥ 1) using `nondeg_lexmin'` (injectivity hypothesis instead of m ≥ 1).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear72

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

theorem VNL_inj' {m : ℕ} (P : SimpleLoop (m + 3)) (hinj : Function.Injective P.v) (s t : ℕ) (hs : s < m + 3) (ht : t < m + 3)
    (h : VNL P s = VNL P t) : s = t := by
  have := hinj h
  have h2 := congrArg Fin.val this
  rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at h2
  exact h2

theorem nondeg_lexmin' {m : ℕ} (P : SimpleLoop (m + 3)) (hinj : Function.Injective P.v)
    (hlex : ∀ j : ℕ, j < m + 3 → (VNL P 0) 0 < (VNL P j) 0 ∨ ((VNL P 0) 0 = (VNL P j) 0 ∧ (VNL P 0) 1 ≤ (VNL P j) 1)) :
    oriP (VNL P (m + 2)) (VNL P 0) (VNL P 1) ≠ 0 := by
  intro hA
  set u := VNL P (m + 2) with hu
  set v := VNL P 0 with hv
  set w := VNL P 1 with hw
  have huv : u ≠ v := fun h => by
    have := VNL_inj' P hinj (m + 2) 0 (by omega) (by omega) h; omega
  have hwv : w ≠ v := fun h => by
    have := VNL_inj' P hinj 1 0 (by omega) (by omega) h; omega
  have lexstrict : ∀ y : Plane, y ≠ v → (v 0 < y 0 ∨ (v 0 = y 0 ∧ v 1 ≤ y 1)) → (0 < y 0 - v 0 ∨ (y 0 - v 0 = 0 ∧ 0 < y 1 - v 1)) := by
    intro y hy h
    rcases h with h | ⟨h0, h1⟩
    · left; linarith
    · right
      refine ⟨by linarith, ?_⟩
      rcases lt_or_eq_of_le h1 with h1 | h1
      · linarith
      · exfalso; apply hy; ext j; fin_cases j
        · simp only [Fin.zero_eta]; linarith
        · simp only [Fin.mk_one]; linarith
  have ha := lexstrict u huv (hlex (m + 2) (by omega))
  have hb := lexstrict w hwv (hlex 1 (by omega))
  have hc : (u 0 - v 0) * (w 1 - v 1) - (u 1 - v 1) * (w 0 - v 0) = 0 := by
    unfold oriP at hA; nlinarith [hA]
  obtain ⟨l, hl, hb0, hb1⟩ := lexpos_collinear _ _ _ _ ha hb hc
  have hadj : segment ℝ u v ∩ segment ℝ v w = {v} := by
    have := adj_edgesL P (m + 2)
    have e1 : VNL P (m + 2 + 1) = v := by rw [show m + 2 + 1 = m + 3 from rfl, VNL_m3]
    have e2 : VNL P (m + 2 + 2) = w := by
      have := VNL_per P 1
      rw [show m + 2 + 2 = 1 + (m + 3) by ring, this]
    rw [e1, e2] at this; exact this
  rcases le_or_gt l 1 with hl1 | hl1
  · -- w = l u + (1-l) v lies on [u,v]
    have hmem : w ∈ segment ℝ u v := ⟨l, 1 - l, hl.le, by linarith, by ring, by
      ext j; fin_cases j
      · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
      · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith⟩
    have : w ∈ segment ℝ u v ∩ segment ℝ v w := ⟨hmem, right_mem_segment ℝ _ _⟩
    rw [hadj] at this; exact hwv this
  · -- u = (1/l) w + (1 - 1/l) v lies on [v,w]
    have hl0 : l ≠ 0 := hl.ne'
    have hmem : u ∈ segment ℝ v w := ⟨1 - 1 / l, 1 / l, by
        have : 1 / l < 1 := (div_lt_one hl).mpr hl1
        linarith, by positivity, by ring, by
      ext j; fin_cases j
      · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; linarith
      · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; linarith⟩
    have : u ∈ segment ℝ u v ∩ segment ℝ v w := ⟨left_mem_segment ℝ _ _, hmem⟩
    rw [hadj] at this; exact huv this


theorem normalize_ccw {m : ℕ} (P : SimpleLoop (m + 3)) (hinjP : Function.Injective P.v) :
    ∃ P' : SimpleLoop (m + 3), loopRegion P' = loopRegion P ∧ (Function.Injective P.v → Function.Injective P'.v) ∧ (∀ x, parF P'.v x = parF P.v x) ∧
      0 < oriP (VNL P' (m + 2)) (VNL P' 0) (VNL P' 1) ∧
      (∀ i : Fin (m + 3), (VNL P' 0) 0 ≤ (P'.v i) 0) ∧
      (∀ j : ℕ, j < m + 3 → (VNL P' 0) 0 < (VNL P' j) 0 ∨ ((VNL P' 0) 0 = (VNL P' j) 0 ∧ (VNL P' 0) 1 ≤ (VNL P' j) 1)) := by
  obtain ⟨P1, hP1, hreg1, hinj1, hlex⟩ := exists_lexmin_reg P
  have hlexN : ∀ j : ℕ, j < m + 3 → (VNL P1 0) 0 < (VNL P1 j) 0 ∨ ((VNL P1 0) 0 = (VNL P1 j) 0 ∧ (VNL P1 0) 1 ≤ (VNL P1 j) 1) := by
    intro j _; exact hlex (j : Fin (m + 3))
  have hne := nondeg_lexmin' P1 (hinj1 hinjP) hlexN
  have hfin : ∀ (Q : SimpleLoop (m + 3)), (∀ x, parF Q.v x = parF P.v x) → loopRegion Q = loopRegion P →
      (Function.Injective P.v → Function.Injective Q.v) → 0 < oriP (VNL Q (m + 2)) (VNL Q 0) (VNL Q 1) →
      (∀ i : Fin (m + 3), (VNL Q 0) 0 ≤ (Q.v i) 0) →
      (∀ j : ℕ, j < m + 3 → (VNL Q 0) 0 < (VNL Q j) 0 ∨ ((VNL Q 0) 0 = (VNL Q j) 0 ∧ (VNL Q 0) 1 ≤ (VNL Q j) 1)) →
      ∃ P' : SimpleLoop (m + 3), loopRegion P' = loopRegion P ∧ (Function.Injective P.v → Function.Injective P'.v) ∧ (∀ x, parF P'.v x = parF P.v x) ∧
        0 < oriP (VNL P' (m + 2)) (VNL P' 0) (VNL P' 1) ∧
        (∀ i : Fin (m + 3), (VNL P' 0) 0 ≤ (P'.v i) 0) ∧
        (∀ j : ℕ, j < m + 3 → (VNL P' 0) 0 < (VNL P' j) 0 ∨ ((VNL P' 0) 0 = (VNL P' j) 0 ∧ (VNL P' 0) 1 ≤ (VNL P' j) 1)) :=
    fun Q h1 hreg hinj h2 h3 h4 => ⟨Q, hreg, hinj, h1, h2, h3, h4⟩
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
    refine hfin (revLoop P1) (fun x => (parF_rev P1 x).trans (hP1 x)) ((loopRegion_rev P1).trans hreg1) (fun h a b hab => by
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
  · exact hfin P1 hP1 hreg1 hinj1 hpos hleft1 hlexN

end Erdos634.Draft.LaczFormal4E


