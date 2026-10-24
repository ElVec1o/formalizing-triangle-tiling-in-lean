-- Draft/LaczFormalDCG19Ear34.lean -- `ear_cut_theorem`: the EMPTY-EAR CASE COMPLETE.  For a SimpleLoop P on Fin (m+3), m ≥ 1, with weakly leftmost vertex 0 and a positively oriented ear (v_{m+2}, v_0, v_1)
--   whose closed triangle contains no other vertex (`hempty`: every other vertex strictly outside), the cut polygon `cutLoop` is a SimpleLoop on Fin (m+2) (strictly fewer vertices) and
--   the parities satisfy: parity(cutLoop) = 0 on the open ear triangle; parity(P) = 1 <-> parity(cutLoop) = 1 or x in the open triangle (off the three edge lines).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear33

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

theorem ear_cut_theorem {m : ℕ} (P : SimpleLoop (m + 3)) (hm : 1 ≤ m) (hA : 0 < oriP (VNL P (m + 2)) (VNL P 0) (VNL P 1))
    (hleft : ∀ i : Fin (m + 3), (VNL P 0) 0 ≤ (P.v i) 0)
    (hempty : ∀ t : ℕ, 2 ≤ t → t ≤ m + 1 → OutTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) (VNL P t)) :
    ∃ Q : SimpleLoop (m + 2), Q.v = (fun j : Fin (m + 2) => P.v j.succ) ∧
      (∀ x ∈ openTri (VNL P (m + 2)) (VNL P 0) (VNL P 1), parF Q.v x = 0) ∧
      ∀ x : Plane, oriP (VNL P (m + 2)) (VNL P 0) x ≠ 0 → oriP (VNL P 0) (VNL P 1) x ≠ 0 → oriP (VNL P 1) (VNL P (m + 2)) x ≠ 0 →
        (parF P.v x = 1 ↔ (parF Q.v x = 1 ∨ x ∈ openTri (VNL P (m + 2)) (VNL P 0) (VNL P 1))) := by
  refine ⟨cutLoop P hm hA hempty, rfl, ?_⟩
  exact ear_caseL P hA hleft hempty

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.ear_cut_theorem
