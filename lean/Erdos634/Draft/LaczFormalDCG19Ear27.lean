-- Draft/LaczFormalDCG19Ear27.lean -- STEP G1/G2 assembly (part 1): the cut loop Q_j = P.v (j+1), j : Fin (m+2).  Its edges are the chord [u,w] (j = last) and the P-edges e_{j+1} (j ≤ m).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear26
import Erdos634.Draft.LaczFormalDCG19Ear14

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

theorem VN_valL {m : ℕ} (P : SimpleLoop (m + 3)) (t : ℕ) (a : Fin (m + 3)) (h : a.val = t % (m + 3)) : VNL P t = P.v a := by
  unfold VNL; congr 1; apply Fin.ext; rw [Fin.val_natCast, h]

theorem VN_lastL {m : ℕ} (P : SimpleLoop (m + 3)) : VNL P (m + 2) = P.v (Fin.last (m + 2)) :=
  VN_valL P _ _ (by rw [Fin.val_last, Nat.mod_eq_of_lt (by omega)])

theorem VN_oneL {m : ℕ} (P : SimpleLoop (m + 3)) : VNL P 1 = P.v 1 :=
  VN_valL P _ _ (by rw [Fin.val_one, Nat.mod_eq_of_lt (by omega)])

theorem QedgeL {m : ℕ} (P : SimpleLoop (m + 3)) (j : Fin (m + 2)) :
    (j.val = m + 1 ∧ P.v j.succ = VNL P (m + 2) ∧ P.v (j + 1).succ = VNL P 1) ∨
    (j.val ≤ m ∧ P.v j.succ = VNL P (j.val + 1) ∧ P.v (j + 1).succ = VNL P (j.val + 2)) := by
  have hj := j.isLt
  have h1 : ((1 : Fin (m + 2)) : ℕ) = 1 := Fin.val_one m
  by_cases h : j.val = m + 1
  · left
    refine ⟨h, ?_, ?_⟩
    · symm; apply VN_valL; rw [Fin.val_succ, h, Nat.mod_eq_of_lt (by omega)]
    · symm; apply VN_valL
      rw [Fin.val_succ, Fin.val_add, h1, h, show m + 1 + 1 = m + 2 from rfl, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]
  · right
    refine ⟨by omega, ?_, ?_⟩
    · symm; apply VN_valL; rw [Fin.val_succ, Nat.mod_eq_of_lt (by omega)]
    · symm; apply VN_valL
      rw [Fin.val_succ, Fin.val_add, h1, Nat.mod_eq_of_lt (show (j.val + 1) < m + 2 by omega), Nat.mod_eq_of_lt (by omega)]

end Erdos634.Draft.LaczFormal4E
