-- Draft/LaczFormalDCG19Ear53.lean -- STEP W3 (index bookkeeping): the three polygons P, P1, P2 of a diagonal split satisfy the hypotheses of `lexmin_windP`
--   (injective vertices, lexicographically minimal vertex 0 resp. r with positively oriented ear): so each takes only the winding values 0 and 1.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4; DCG 48 (2012), Sect. 6), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear52

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

theorem sub_one_val {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i : Fin k) :
    (i - 1).val = if i.val = 0 then k - 1 else i.val - 1 := by
  have h : (i - 1) + 1 = i := sub_add_cancel i 1
  have h2 := congrArg Fin.val h
  rw [fin_val_add_one hk] at h2
  have hj := (i - 1).isLt
  have hi := i.isLt
  by_cases hj1 : (i - 1).val + 1 < k
  · rw [Nat.mod_eq_of_lt hj1] at h2
    rw [if_neg (by omega)]; omega
  · have : (i - 1).val + 1 = k := by omega
    rw [this, Nat.mod_self] at h2
    rw [if_pos h2.symm]; omega

theorem lexP {m : ℕ} (P : SimpleLoop (m + 3))
    (hlex : ∀ j : ℕ, j < m + 3 → (VNL P 0) 0 < (VNL P j) 0 ∨ ((VNL P 0) 0 = (VNL P j) 0 ∧ (VNL P 0) 1 ≤ (VNL P j) 1)) :
    ∀ j : Fin (m + 3), (P.v 0) 0 < (P.v j) 0 ∨ ((P.v 0) 0 = (P.v j) 0 ∧ (P.v 0) 1 ≤ (P.v j) 1) := by
  intro j
  have := hlex j.val j.isLt
  have e1 : VNL P j.val = P.v j := by unfold VNL; rw [Fin.cast_val_eq_self]
  rw [e1, VN_zeroL] at this
  exact this

theorem hAP {m : ℕ} (P : SimpleLoop (m + 3)) (hA : 0 < oriP (VNL P (m + 2)) (VNL P 0) (VNL P 1)) :
    0 < oriP (P.v (0 - 1)) (P.v 0) (P.v (0 + 1)) := by
  have h1 : (0 : Fin (m + 3)) - 1 = ((m + 2 : ℕ) : Fin (m + 3)) := by
    rw [zero_sub]
    have hk : ((m + 2 : ℕ) : Fin (m + 3)) + 1 = 0 := by rw [← Nat.cast_succ]; exact Fin.natCast_self (m + 3)
    exact (eq_neg_of_add_eq_zero_left hk).symm
  rw [h1, zero_add]
  have e0 : VNL P 0 = P.v 0 := VN_zeroL P
  have e1 : VNL P 1 = P.v 1 := VN_oneL P
  have e2 : VNL P (m + 2) = P.v ((m + 2 : ℕ) : Fin (m + 3)) := rfl
  rw [e0, e1, e2] at hA
  exact hA

end Erdos634.Draft.LaczFormal4E
