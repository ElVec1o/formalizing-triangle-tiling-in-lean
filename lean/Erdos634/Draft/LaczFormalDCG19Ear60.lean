-- Draft/LaczFormalDCG19Ear60.lean -- STEP E4 (assembled): `ear_wind`.  In the empty-ear situation of `ear_cut_theorem` (SimpleLoop P on Fin (m+3), ccw ear (v_{m+2}, v_0, v_1), vertex 0 weakly leftmost, no other vertex in the closed triangle),
--   the cut loop Q has winding number 0 on the open ear triangle and P has winding number 1 there; outside the closed ear triangle the two winding numbers agree.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4; DCG 48 (2012), Sect. 6), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear59
import Erdos634.Draft.LaczFormalDCG19Ear29
import Erdos634.Draft.LaczFormalDCG19Ear33

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

namespace Erdos634.Draft.LaczFormal4E

theorem chord_not_out (u v w q : Plane) (hA : 0 < oriP u v w) (hq : q ∈ segment ℝ u w) : ¬ OutTri u v w q := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hq
  have e1 : oriP u v (a • u + b • w) = b * oriP u v w := by
    rw [oriP_comb _ _ _ _ _ _ hab, oriP_self_left]; ring
  have e2 : oriP v w (a • u + b • w) = a * oriP v w u := by
    rw [oriP_comb _ _ _ _ _ _ hab, oriP_self_right]; ring
  have e3 : oriP w u (a • u + b • w) = 0 := by
    rw [oriP_comb _ _ _ _ _ _ hab, oriP_self_right, oriP_self_left]; ring
  have c1 : oriP v w u = oriP u v w := oriP_cyc _ _ _
  rintro (h | h | h)
  · rw [e1] at h; nlinarith
  · rw [e2, c1] at h; nlinarith
  · rw [e3] at h; exact lt_irrefl _ h

theorem ear_wind {m : ℕ} (P : SimpleLoop (m + 3)) (hA : 0 < oriP (VNL P (m + 2)) (VNL P 0) (VNL P 1))
    (hleft : ∀ i : Fin (m + 3), (VNL P 0) 0 ≤ (P.v i) 0)
    (hempty : ∀ t : ℕ, 2 ≤ t → t ≤ m + 1 → OutTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) (VNL P t)) :
    (∀ x ∈ openTri (VNL P (m + 2)) (VNL P 0) (VNL P 1),
        windP (fun j : Fin (m + 2) => P.v j.succ) x = 0 ∧ windP P.v x = 1) ∧
    (∀ z, OutTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) z → windP P.v z = windP (fun j : Fin (m + 2) => P.v j.succ) z) := by
  obtain ⟨hv, hl, hdis⟩ := ear_hypsL P hA hleft hempty
  have e0 : VNL P 0 = P.v 0 := VN_zeroL P
  have e1 : VNL P 1 = P.v 1 := VN_oneL P
  have e2 : VNL P (m + 2) = P.v (Fin.last (m + 2)) := VN_lastL P
  have hdis' : ∀ q ∈ edgeSetP (fun j : Fin (m + 2) => P.v j.succ), q ∉ openTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) := hdis
  have hz := windP_zero_openTri (fun j : Fin (m + 2) => P.v j.succ) _ _ _ hA hv hl hdis'
  have hchord : ∀ z, z ∈ segment ℝ (VNL P (m + 2)) (VNL P 1) → ¬ (0 < oriP (VNL P 1) (VNL P (m + 2)) z) := by
    intro z hz' hpos
    have := oriP_seg_zero' _ _ _ hz'
    linarith
  refine ⟨fun x hx => ?_, fun z hz' => ?_⟩
  · refine ⟨hz x hx, ?_⟩
    have hnot : x ∉ segment ℝ (P.v (Fin.last (m + 2))) (P.v 1) := by
      rw [← e2, ← e1]; intro hm; exact hchord x hm hx.2.2
    have := windP_ear m P.v x hnot
    rw [← e2, ← e0, ← e1] at this
    rw [this, hz x hx, twP_in _ _ _ _ hx.1 hx.2.1 hx.2.2]; norm_num
  · have hnot : z ∉ segment ℝ (P.v (Fin.last (m + 2))) (P.v 1) := by
      rw [← e2, ← e1]; intro hm; exact chord_not_out _ _ _ _ hA hm hz'
    have := windP_ear m P.v z hnot
    rw [← e2, ← e0, ← e1] at this
    rw [this, twP_out _ _ _ _ hA hz']; ring

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.ear_wind
