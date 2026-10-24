-- Draft/LaczFormalDCG19Ear23.lean -- `ear_case`: ear_step (Ear14) with its three geometric hypotheses discharged by `ear_hyps` (Ear22).  For a SimplePoly P on Fin (m+3) with weakly leftmost vertex 0,
--   positively oriented ear (v_{m+2}, v_0, v_1) containing no other vertex: parity(Q) = 0 on the open ear triangle and parity(P) = 1 <-> parity(Q) = 1 or x in the open triangle, off the 3 edge lines.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear22

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

theorem ear_case {m : ℕ} (P : SimplePoly (m + 3)) (hA : 0 < oriP (VN P (m + 2)) (VN P 0) (VN P 1))
    (hleft : ∀ i : Fin (m + 3), (VN P 0) 0 ≤ (P.v i) 0)
    (hempty : ∀ t : ℕ, 2 ≤ t → t ≤ m + 1 → OutTri (VN P (m + 2)) (VN P 0) (VN P 1) (VN P t)) :
    (∀ x ∈ openTri (VN P (m + 2)) (VN P 0) (VN P 1), parF (fun j : Fin (m + 2) => P.v j.succ) x = 0) ∧
    ∀ x : Plane, oriP (VN P (m + 2)) (VN P 0) x ≠ 0 → oriP (VN P 0) (VN P 1) x ≠ 0 → oriP (VN P 1) (VN P (m + 2)) x ≠ 0 →
      (parF P.v x = 1 ↔ (parF (fun j : Fin (m + 2) => P.v j.succ) x = 1 ∨ x ∈ openTri (VN P (m + 2)) (VN P 0) (VN P 1))) := by
  obtain ⟨hv, hl, hdis⟩ := ear_hyps P hA hleft hempty
  have e0 : VN P 0 = P.v 0 := VN_zero P
  have e1 : VN P 1 = P.v 1 := VN_one P
  have e2 : VN P (m + 2) = P.v (Fin.last (m + 2)) := VN_last P
  simp only [e0, e1, e2] at hA hv hl hdis ⊢
  exact ear_step m P.v hA hv hl hdis

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.ear_case
