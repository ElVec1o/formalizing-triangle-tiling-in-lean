-- Draft/LaczFormalDCG19Ear29.lean -- `ear_caseL`: ear_step (Ear14) with its three geometric hypotheses discharged by `ear_hypsL` (Ear28).  For a SimpleLoop P on Fin (m+3) with weakly leftmost vertex 0,
--   positively oriented ear (v_{m+2}, v_0, v_1) containing no other vertex: parity(Q) = 0 on the open ear triangle and parity(P) = 1 <-> parity(Q) = 1 or x in the open triangle, off the 3 edge lines.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear28

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

theorem ear_caseL {m : ℕ} (P : SimpleLoop (m + 3)) (hA : 0 < oriP (VNL P (m + 2)) (VNL P 0) (VNL P 1))
    (hleft : ∀ i : Fin (m + 3), (VNL P 0) 0 ≤ (P.v i) 0)
    (hempty : ∀ t : ℕ, 2 ≤ t → t ≤ m + 1 → OutTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) (VNL P t)) :
    (∀ x ∈ openTri (VNL P (m + 2)) (VNL P 0) (VNL P 1), parF (fun j : Fin (m + 2) => P.v j.succ) x = 0) ∧
    ∀ x : Plane, oriP (VNL P (m + 2)) (VNL P 0) x ≠ 0 → oriP (VNL P 0) (VNL P 1) x ≠ 0 → oriP (VNL P 1) (VNL P (m + 2)) x ≠ 0 →
      (parF P.v x = 1 ↔ (parF (fun j : Fin (m + 2) => P.v j.succ) x = 1 ∨ x ∈ openTri (VNL P (m + 2)) (VNL P 0) (VNL P 1))) := by
  obtain ⟨hv, hl, hdis⟩ := ear_hypsL P hA hleft hempty
  have e0 : VNL P 0 = P.v 0 := VN_zeroL P
  have e1 : VNL P 1 = P.v 1 := VN_oneL P
  have e2 : VNL P (m + 2) = P.v (Fin.last (m + 2)) := VN_lastL P
  simp only [e0, e1, e2] at hA hv hl hdis ⊢
  exact ear_step m P.v hA hv hl hdis

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.ear_case
