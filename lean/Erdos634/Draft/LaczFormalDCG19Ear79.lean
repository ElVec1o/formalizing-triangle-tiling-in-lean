-- Draft/LaczFormalDCG19Ear79.lean -- H2 (ear geometry, part 1): local constancy of windP off the edges (`windP_locConst`); in the empty-ear situation
--   edgeSetP Q ∩ closedTri ⊆ chord (`edgeQ_inter_closedTri`) and chord ∩ edgeSetP P ⊆ {u,w} (`chord_inter_edgeP`).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear78
import Erdos634.Draft.LaczFormalDCG19Ear65
import Erdos634.Draft.LaczFormalDCG19Ear32

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4
open Fin.NatCast
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP wind edgeSet)
local notation "tC" => Erdos634.Draft.LaczFormal.WN.toC

namespace Erdos634.Draft.LaczFormal4E

theorem windP_locConst {n : ℕ} [NeZero n] (f : Fin n → Plane) (z : Plane) (hz : z ∉ edgeSetP f) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y, dist y z < ε → y ∉ edgeSetP f ∧ windP f y = windP f z := by
  have hzC : tC z ∉ edgeSet (fun i => tC (f i)) := fun h => hz ((Erdos634.Draft.LaczFormal.WN.mem_edgeSetP_iff f z).mpr h)
  obtain ⟨ε, hε, hlc⟩ := Erdos634.Draft.LaczFormal.WN.wind_locallyConstant (fun i => tC (f i)) (tC z) hzC
  refine ⟨ε, hε, fun y hy => ?_⟩
  have hd : dist (tC y) (tC z) < ε := by rw [LinearIsometryEquiv.dist_map]; exact hy
  obtain ⟨h1, h2⟩ := hlc (tC y) hd
  exact ⟨fun h => h1 ((Erdos634.Draft.LaczFormal.WN.mem_edgeSetP_iff f y).mp h), h2⟩

theorem edgeQ_inter_closedTri {m : ℕ} (P : SimpleLoop (m + 3)) (hm : 1 ≤ m) (hA : 0 < oriP (VNL P (m + 2)) (VNL P 0) (VNL P 1))
    (hleft : ∀ i : Fin (m + 3), (VNL P 0) 0 ≤ (P.v i) 0)
    (hempty : ∀ t : ℕ, 2 ≤ t → t ≤ m + 1 → OutTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) (VNL P t)) :
    ∀ z ∈ edgeSetP (fun j : Fin (m + 2) => P.v j.succ), z ∈ closedTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) →
      z ∈ segment ℝ (VNL P (m + 2)) (VNL P 1) := by
  obtain ⟨_, _, hdis⟩ := ear_hypsL P hA hleft hempty
  intro z hzE hzT
  have hzE' := hzE
  obtain ⟨j, hzj⟩ := Set.mem_iUnion.mp hzE
  have hj := j.isLt
  rcases QedgeL P j with ⟨hj1, e1, e2⟩ | ⟨hj1, e1, e2⟩
  · have : z ∈ segment ℝ (P.v j.succ) (P.v (j + 1).succ) := hzj
    rw [e1, e2, VN_oneL] at this
    simpa [VN_oneL] using this
  · have hmem : z ∈ segment ℝ (VNL P (j.val + 1)) (VNL P (j.val + 2)) := by
      have : z ∈ segment ℝ (P.v j.succ) (P.v (j + 1).succ) := hzj
      rwa [e1, e2] at this
    have hf := edge_factsL P (j.val + 1) (by omega) (by omega)
    have hnot : z ∉ openTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) := hdis z hzE'
    obtain ⟨g1, g2, g3⟩ := hzT
    have hsum : ¬ (0 < oriP (VNL P (m + 2)) (VNL P 0) z ∧ 0 < oriP (VNL P 0) (VNL P 1) z ∧ 0 < oriP (VNL P 1) (VNL P (m + 2)) z) := hnot
    by_cases h1 : oriP (VNL P (m + 2)) (VNL P 0) z = 0
    · have hs := side_uv _ _ _ z hA h1 g2 g3
      have := hf.2.2.1 z hmem hs
      rw [this]; exact left_mem_segment ℝ _ _
    by_cases h2 : oriP (VNL P 0) (VNL P 1) z = 0
    · have hs := side_vw _ _ _ z hA g1 h2 g3
      have := hf.2.2.2 z hmem hs
      rw [this]; exact right_mem_segment ℝ _ _
    by_cases h3 : oriP (VNL P 1) (VNL P (m + 2)) z = 0
    · have hs := side_wu _ _ _ z hA g1 g2 h3
      rw [segment_symm] at hs; exact hs
    exfalso
    exact hsum ⟨lt_of_le_of_ne g1 (Ne.symm h1), lt_of_le_of_ne g2 (Ne.symm h2), lt_of_le_of_ne g3 (Ne.symm h3)⟩

theorem chord_inter_edgeP {m : ℕ} (P : SimpleLoop (m + 3)) (hm : 1 ≤ m) (hA : 0 < oriP (VNL P (m + 2)) (VNL P 0) (VNL P 1))
    (hempty : ∀ t : ℕ, 2 ≤ t → t ≤ m + 1 → OutTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) (VNL P t)) :
    ∀ z ∈ segment ℝ (VNL P (m + 2)) (VNL P 1), z ∈ edgeSetP P.v → z = VNL P (m + 2) ∨ z = VNL P 1 := by
  intro z hzc hzE
  obtain ⟨i, hi, hzi⟩ := (edgeP_mem P z).mp hzE
  have hc3 : oriP (VNL P 1) (VNL P (m + 2)) z = 0 := oriP_seg_zero' _ _ _ hzc
  have hs := ori_sum (VNL P (m + 2)) (VNL P 0) (VNL P 1) z
  by_cases hi0 : i = 0
  · subst hi0
    right
    have h2 : oriP (VNL P 0) (VNL P 1) z = 0 := oriP_seg_zero _ _ _ hzi
    exact pt_eq_w _ _ _ z hA h2 hc3
  by_cases hil : i = m + 2
  · subst hil
    left
    have e : VNL P (m + 2 + 1) = VNL P 0 := by rw [show m + 2 + 1 = m + 3 from rfl, VNL_m3]
    rw [e] at hzi
    have h1 : oriP (VNL P (m + 2)) (VNL P 0) z = 0 := oriP_seg_zero _ _ _ hzi
    exact pt_eq_u _ _ _ z hA h1 hc3
  by_cases hi1 : i = 1
  · subst hi1
    have := chord_first P hm hA hempty
    have hz : z ∈ segment ℝ (VNL P (m + 2)) (VNL P 1) ∩ segment ℝ (VNL P 1) (VNL P 2) := ⟨hzc, hzi⟩
    rw [this] at hz; right; exact hz
  by_cases him : i = m + 1
  · subst him
    have := chord_last P hm hA hempty
    have hz : z ∈ segment ℝ (VNL P (m + 1)) (VNL P (m + 2)) ∩ segment ℝ (VNL P (m + 2)) (VNL P 1) := ⟨hzi, hzc⟩
    rw [this] at hz; left; exact hz
  exfalso
  exact Set.disjoint_left.mp (chord_dis P hA hempty i (by omega) (by omega)) hzi hzc

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.chord_inter_edgeP
