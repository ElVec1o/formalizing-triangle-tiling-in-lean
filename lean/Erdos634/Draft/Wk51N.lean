import Erdos634.Draft.Wk51M
import Erdos634.Draft.LaczFormalDCG19Ear67

/-!
# Wk51N: edge sets have empty interior, so points off finitely many edges are dense (DCG 19 Lemma 7, atom R6, topology)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
* `seg_interior_empty`: a segment of the plane has empty interior (it lies on a line `oriP a b = 0`, or is a point).
* `interior_union_seg`: a finite union of segments has empty interior; hence `Dense` complement (`dense_compl_of_segs`).
* `region_sub_closure_generic`: for an open set `U` and a finite union `G` of segments, `U ⊆ closure (U \ G)`.
-/

namespace Erdos634.Draft.Wk51

open scoped Classical
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49 Erdos634.Draft.Wk50
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

theorem seg_interior_empty (a b : Plane) : interior (segment ℝ a b) = ∅ := by
  by_cases hab : a = b
  · subst hab; rw [segment_same]; exact interior_singleton a
  · rw [Set.eq_empty_iff_forall_notMem]
    intro z hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
    have hzs : z ∈ segment ℝ a b := interior_subset hz
    set w : Plane := b - a with hw
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hab))
    set n : Plane := !₂[-(w 1), w 0] with hn
    have hnn : ‖n‖ = ‖w‖ := by
      have h1 := norm_sq_eq n
      have h2 := norm_sq_eq w
      have : ‖n‖ ^ 2 = ‖w‖ ^ 2 := by rw [h1, h2]; simp [hn]; ring
      nlinarith [norm_nonneg n, norm_nonneg w]
    set δ : ℝ := ε / (2 * ‖w‖) with hδ
    have hδ0 : 0 < δ := by positivity
    have hp : z + δ • n ∈ segment ℝ a b := by
      apply interior_subset (hball ?_)
      rw [Metric.mem_ball, dist_eq_norm]
      have : z + δ • n - z = δ • n := by abel
      rw [this, norm_smul, hnn, Real.norm_eq_abs, abs_of_pos hδ0]
      rw [hδ]; field_simp; linarith
    have e1 := oriP_seg_zero a b z hzs
    have e2 := oriP_seg_zero a b _ hp
    unfold oriP at e1 e2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hn] at e2
    have : δ * (w 0 ^ 2 + w 1 ^ 2) = 0 := by
      simp only [hw, PiLp.sub_apply] at e1 e2 ⊢
      simp at e2
      nlinarith
    have hw2 : w 0 ^ 2 + w 1 ^ 2 = ‖w‖ ^ 2 := (norm_sq_eq w).symm
    rw [hw2] at this
    have : 0 < δ * ‖w‖ ^ 2 := by positivity
    linarith

theorem interior_union_seg {ι : Type*} (s : Finset ι) (a b : ι → Plane) : interior (⋃ i ∈ s, segment ℝ (a i) (b i)) = ∅ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert]
    rw [interior_union_isClosed_of_interior_empty (isCompact_seg _ _).isClosed ih]
    exact seg_interior_empty _ _

theorem interior_edgeSetP {n : ℕ} [NeZero n] (f : Fin n → Plane) : interior (edgeSetP f) = ∅ := by
  have := interior_union_seg (Finset.univ : Finset (Fin n)) (fun i => f i) (fun i => f (i + 1))
  unfold edgeSetP
  simpa using this

theorem interior_union_closed {s t : Set Plane} (hs : IsClosed s) (hs' : interior s = ∅) (ht : interior t = ∅) :
    interior (s ∪ t) = ∅ := by
  rw [interior_union_isClosed_of_interior_empty hs ht, hs']

theorem region_sub_closure_generic {U G : Set Plane} (hU : IsOpen U) (hG : interior G = ∅) : U ⊆ closure (U \ G) := by
  have hd : Dense Gᶜ := interior_eq_empty_iff_dense_compl.mp hG
  have := hd.open_subset_closure_inter hU
  intro z hz
  have h := this hz
  have e : U ∩ Gᶜ = U \ G := rfl
  rwa [e] at h

end Erdos634.Draft.Wk51
