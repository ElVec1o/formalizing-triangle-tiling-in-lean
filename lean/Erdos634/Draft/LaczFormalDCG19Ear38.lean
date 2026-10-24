-- Draft/LaczFormalDCG19Ear38.lean -- STEP D3b: `x_pos` (the deepest vertex x lies strictly inside both side lines), `diag_first`, `diag_last`: the diagonal [v,x] meets the sides e_0 = [v,w] and e_{m+2} = [u,v] only at v.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear37

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

theorem x_pos {m : ℕ} (P : SimpleLoop (m + 3)) (hA : 0 < oriP (VNL P (m + 2)) (VNL P 0) (VNL P 1))
    (t : ℕ) (ht1 : 2 ≤ t) (ht2 : t ≤ m + 1) (hxT : ¬ OutTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) (VNL P t))
    (hxu : VNL P t ≠ VNL P (m + 2)) (hxw : VNL P t ≠ VNL P 1) :
    0 < oriP (VNL P (m + 2)) (VNL P 0) (VNL P t) ∧ 0 < oriP (VNL P 0) (VNL P 1) (VNL P t) := by
  have hft := edge_factsL P t (by omega) (by omega)
  unfold OutTri at hxT
  push Not at hxT
  obtain ⟨x1, x2, x3⟩ := hxT
  constructor
  · rcases lt_or_eq_of_le x1 with h | h
    · exact h
    · exfalso
      exact hxu (hft.2.2.1 _ (left_mem_segment ℝ _ _) (side_uv _ _ _ _ hA h.symm x2 x3))
  · rcases lt_or_eq_of_le x2 with h | h
    · exact h
    · exfalso
      exact hxw (hft.2.2.2 _ (left_mem_segment ℝ _ _) (side_vw _ _ _ _ hA x1 h.symm x3))

theorem diag_first {m : ℕ} (P : SimpleLoop (m + 3)) (t : ℕ) (hg2 : 0 < oriP (VNL P 0) (VNL P 1) (VNL P t)) :
    ∀ z ∈ segment ℝ (VNL P 0) (VNL P 1), z ∈ segment ℝ (VNL P 0) (VNL P t) → z = VNL P 0 := by
  intro z hz1 hz2
  have h0 := oriP_seg_zero _ _ _ hz1
  rw [segment_eq_image'] at hz2
  obtain ⟨τ, ⟨τ0, τ1⟩, hzτ⟩ := hz2
  rw [← hzτ, oriP_seg, oriP_self_left] at h0
  have : τ = 0 := by
    have : τ * oriP (VNL P 0) (VNL P 1) (VNL P t) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hg2.ne'
  rw [← hzτ, this]; simp

theorem diag_last {m : ℕ} (P : SimpleLoop (m + 3)) (t : ℕ) (hg1 : 0 < oriP (VNL P (m + 2)) (VNL P 0) (VNL P t)) :
    ∀ z ∈ segment ℝ (VNL P (m + 2)) (VNL P 0), z ∈ segment ℝ (VNL P 0) (VNL P t) → z = VNL P 0 := by
  intro z hz1 hz2
  have h0 := oriP_seg_zero _ _ _ hz1
  rw [segment_eq_image'] at hz2
  obtain ⟨τ, ⟨τ0, τ1⟩, hzτ⟩ := hz2
  rw [← hzτ, oriP_seg, oriP_self_right] at h0
  have : τ = 0 := by
    have : τ * oriP (VNL P (m + 2)) (VNL P 0) (VNL P t) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hg1.ne'
  rw [← hzτ, this]; simp

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.diag_last
