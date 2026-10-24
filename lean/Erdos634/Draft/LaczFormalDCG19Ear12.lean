-- Draft/LaczFormalDCG19Ear12.lean -- STEP B5a' : the ear identity for vertex loops indexed by `Fin`: removing vertex 0 of a loop `f : Fin (m+3) → Plane` changes the crossing parity
--   by exactly the parity of the triangle (f last, f 0, f 1).  (Fin-level version of `parL_ear`, Ear4's input.)
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19PolyG1

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4

namespace Erdos634.Draft.LaczFormal4E

/-- Crossing parity of the closed vertex loop `f`. -/
noncomputable def parF {n : ℕ} [NeZero n] (f : Fin n → Plane) (x : Plane) : ZMod 2 := ∑ i : Fin n, crossc (f i) (f (i + 1)) x

theorem parF_ear (m : ℕ) (f : Fin (m + 3) → Plane) (x : Plane) :
    parF f x = parF (fun j : Fin (m + 2) => f j.succ) x +
      (crossc (f (Fin.last _)) (f 0) x + crossc (f 0) (f 1) x + crossc (f 1) (f (Fin.last _)) x) := by
  unfold parF
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (n := m + 1)]
  have h2 : ∀ j : Fin (m + 1), (j.castSucc.succ : Fin (m + 3)) + 1 = j.succ.succ := by
    intro j; ext; simp [Fin.val_add]; omega
  have h3 : ∀ j : Fin (m + 1), (j.castSucc : Fin (m + 2)) + 1 = j.succ := by
    intro j; ext; simp
  simp only [h2, h3, Fin.succ_last, Fin.last_add_one, Fin.succ_zero_eq_one, zero_add]
  rw [crossc_symm (f 1) (f (Fin.last _)) x]
  generalize (∑ k : Fin (m + 1), crossc (f k.castSucc.succ) (f k.succ.succ) x) = S
  generalize crossc (f 0) (f 1) x = a
  generalize crossc (f (Fin.last _)) (f 0) x = b
  generalize crossc (f (Fin.last _)) (f 1) x = c
  revert S a b c; decide

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.parF_ear
