-- Draft/LaczFormalDCG19Ear58.lean -- STEP E2: EAR ADDITIVITY OF THE WINDING NUMBER.  For a loop f : Fin (m+3) → Plane and z off the chord [f last, f 1]:
--   windP f z = windP (f ∘ succ) z + twP (f last) (f 0) (f 1) z  (the chord steps u→w and w→u cancel).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4; DCG 48 (2012), Sect. 6), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear57

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast
open Erdos634.Draft.LaczFormal.WN (wind turnSum angStep windP)
local notation "tC" => Erdos634.Draft.LaczFormal.WN.toC

namespace Erdos634.Draft.LaczFormal4E

theorem windP_ear (m : ℕ) (f : Fin (m + 3) → Plane) (z : Plane) (hz : z ∉ segment ℝ (f (Fin.last _)) (f 1)) :
    windP f z = windP (fun j : Fin (m + 2) => f j.succ) z + twP (f (Fin.last _)) (f 0) (f 1) z := by
  set A : Plane → Plane → ℝ := fun a b => Complex.arg ((tC b - tC z) / (tC a - tC z)) with hA
  have hcan : A (f (Fin.last _)) (f 1) + A (f 1) (f (Fin.last _)) = 0 := by
    have hz' : tC z ∉ segment ℝ (tC (f (Fin.last _))) (tC (f 1)) := by
      rw [← Erdos634.Draft.LaczFormal.WN.mem_segment_toC]; exact hz
    exact arg_cancel _ _ (tC z) hz'
  have hP : turnSum (fun i => tC (f i)) (tC z) = ∑ i : Fin (m + 3), A (f i) (f (i + 1)) := rfl
  have hQ : turnSum (fun j : Fin (m + 2) => tC (f j.succ)) (tC z) = ∑ j : Fin (m + 2), A (f j.succ) (f (j + 1).succ) := rfl
  have key : ∑ i : Fin (m + 3), A (f i) (f (i + 1)) =
      ∑ j : Fin (m + 2), A (f j.succ) (f (j + 1).succ) + (A (f (Fin.last _)) (f 0) + A (f 0) (f 1) + A (f 1) (f (Fin.last _))) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (n := m + 1)]
    have h2 : ∀ j : Fin (m + 1), (j.castSucc.succ : Fin (m + 3)) + 1 = j.succ.succ := by
      intro j; ext; simp [Fin.val_add]; omega
    have h3 : ∀ j : Fin (m + 1), (j.castSucc : Fin (m + 2)) + 1 = j.succ := by
      intro j; ext; simp
    simp only [h2, h3, Fin.succ_last, Fin.last_add_one, Fin.succ_zero_eq_one, zero_add]
    linarith [hcan]
  unfold windP wind
  rw [hP, hQ, key]
  unfold twP
  rw [← add_div]

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.windP_ear
