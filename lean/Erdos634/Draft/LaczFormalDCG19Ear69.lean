-- Draft/LaczFormalDCG19Ear69.lean -- STEP D-a: the pieces P1, P2 of a diagonal split have winding values only 0 and 1 (`windP1_01`, `windP2_01`): `lexmin_windP` at the lexicographically minimal vertex v
--   (index 0 of P1 with ear (x,v,w); index r of P2 with ear (u,v,x)).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4; DCG 48 (2012), Sect. 6), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear68

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4
open Fin.NatCast
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

namespace Erdos634.Draft.LaczFormal4E

theorem windP1_01 {m : ℕ} {P : SimpleLoop (m + 3)} {t : ℕ} (H : SplitHyp P t)
    (hlex : ∀ j : ℕ, j < m + 3 → (VNL P 0) 0 < (VNL P j) 0 ∨ ((VNL P 0) 0 = (VNL P j) 0 ∧ (VNL P 0) 1 ≤ (VNL P j) 1)) :
    ∀ z, z ∉ edgeSetP (P1 H).v → windP (P1 H).v z = 0 ∨ windP (P1 H).v z = 1 := by
  have ht1 := H.ht1
  have ht2 := H.ht2
  have hv : ∀ j : Fin (t + 1), (P1 H).v j = VNL P j.val := fun j => by
    show f1 P t j.val = _; exact f1_lt P t j.val (by have := j.isLt; omega)
  refine lexmin_windP (by omega) (P1 H) ?_ 0 ?_ ?_
  · intro a b h
    rw [hv, hv] at h
    exact Fin.ext (VNL_inj P H.hm _ _ (by have := a.isLt; omega) (by have := b.isLt; omega) h)
  · intro j
    rw [hv, hv]
    have := hlex j.val (by have := j.isLt; omega)
    simpa using this
  · have h1 : ((0 : Fin (t + 1)) - 1).val = t := by
      rw [sub_one_val (k := t + 1) (by omega) 0]; simp
    have h2 : ((0 : Fin (t + 1)) + 1).val = 1 := by
      rw [fin_val_add_one (k := t + 1) (by omega) 0]; simp; omega
    have e1 : (P1 H).v (0 - 1) = VNL P t := by
      show f1 P t ((0 - 1 : Fin (t + 1)).val) = _; rw [h1]; exact f1_lt P t t le_rfl
    have e2 : (P1 H).v (0 + 1) = VNL P 1 := by
      show f1 P t ((0 + 1 : Fin (t + 1)).val) = _; rw [h2]; exact f1_lt P t 1 (by omega)
    have e0 : (P1 H).v 0 = VNL P 0 := by
      have := hv 0; simpa using this
    rw [e1, e2, e0]
    have := H.xpos.2
    rw [← oriP_cyc (VNL P t) (VNL P 0) (VNL P 1)] at *
    exact this

theorem windP2_01 {m : ℕ} {P : SimpleLoop (m + 3)} {t : ℕ} (H : SplitHyp P t) (r : ℕ) (hr : t + r = m + 3)
    (hlex : ∀ j : ℕ, j < m + 3 → (VNL P 0) 0 < (VNL P j) 0 ∨ ((VNL P 0) 0 = (VNL P j) 0 ∧ (VNL P 0) 1 ≤ (VNL P j) 1)) :
    ∀ z, z ∉ edgeSetP (P2 H r hr).v → windP (P2 H r hr).v z = 0 ∨ windP (P2 H r hr).v z = 1 := by
  have ht1 := H.ht1
  have ht2 := H.ht2
  have hv : ∀ j : Fin (r + 1), (P2 H r hr).v j = VNL P (t + j.val) := fun j => by
    show f2 P t r j.val = _; exact f2_lt P t r j.val (by have := j.isLt; omega)
  have hrr : (((r : ℕ) : Fin (r + 1))).val = r := by
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  refine lexmin_windP (by omega) (P2 H r hr) ?_ ((r : ℕ) : Fin (r + 1)) ?_ ?_
  · intro a b h
    rw [hv, hv] at h
    have ha := a.isLt
    have hb := b.isLt
    apply Fin.ext
    by_cases ha' : t + a.val = m + 3 <;> by_cases hb' : t + b.val = m + 3
    · omega
    · rw [ha', VNL_m3] at h
      have := VNL_inj P H.hm 0 (t + b.val) (by omega) (by omega) h
      omega
    · rw [hb', VNL_m3] at h
      have := VNL_inj P H.hm (t + a.val) 0 (by omega) (by omega) h
      omega
    · have := VNL_inj P H.hm (t + a.val) (t + b.val) (by omega) (by omega) h
      omega
  · intro j
    have hj := j.isLt
    rw [hv, hv, hrr, show t + r = m + 3 by omega, VNL_m3]
    by_cases hh : t + j.val = m + 3
    · rw [hh, VNL_m3]; exact Or.inr ⟨rfl, le_rfl⟩
    · exact hlex _ (by omega)
  · have hr1 : 1 ≤ r := by omega
    have h1 : ((((r : ℕ) : Fin (r + 1))) - 1).val = r - 1 := by
      rw [sub_one_val (by omega), hrr, if_neg (by omega)]
    have h2 : ((((r : ℕ) : Fin (r + 1))) + 1).val = 0 := by
      rw [fin_val_add_one (by omega), hrr, Nat.mod_self]
    have e1 : (P2 H r hr).v (((r : ℕ) : Fin (r + 1)) - 1) = VNL P (m + 2) := by
      show f2 P t r ((((r : ℕ) : Fin (r + 1)) - 1).val) = _
      rw [h1, f2_lt P t r (r - 1) (by omega)]; congr 1; omega
    have e2 : (P2 H r hr).v (((r : ℕ) : Fin (r + 1)) + 1) = VNL P t := by
      show f2 P t r ((((r : ℕ) : Fin (r + 1)) + 1).val) = _
      rw [h2, f2_lt P t r 0 (by omega)]; simp
    have e0 : (P2 H r hr).v ((r : ℕ) : Fin (r + 1)) = VNL P 0 := by
      show f2 P t r (((r : ℕ) : Fin (r + 1)).val) = _
      rw [hrr, f2_lt P t r r le_rfl, show t + r = m + 3 by omega, VNL_m3]
    rw [e1, e2, e0]
    exact H.xpos.1

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.windP2_01
