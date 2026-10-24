-- Draft/LaczFormalDCG19Ear67.lean -- STEP E7 (topology): the winding region {z off the edges, windP ≠ 0} is open (`isOpen_wregion`); segments and finite unions of segments (`edgeSetP`) have empty interior;
--   an open set minus a nowhere-dense closed set is dense in it (`open_sub_closure_diff`).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4; DCG 48 (2012), Sect. 6), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear66

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4
open Fin.NatCast
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP wind edgeSet)
local notation "tC" => Erdos634.Draft.LaczFormal.WN.toC

namespace Erdos634.Draft.LaczFormal4E

theorem isClosed_edgeSetP {n : ℕ} [NeZero n] (f : Fin n → Plane) : IsClosed (edgeSetP f) := (isCompact_edgeSetP f).isClosed

theorem isOpen_wregion {n : ℕ} [NeZero n] (f : Fin n → Plane) : IsOpen {z | z ∉ edgeSetP f ∧ windP f z ≠ 0} := by
  rw [isOpen_iff_mem_nhds]
  intro z ⟨hz, hw⟩
  have hzC : tC z ∉ edgeSet (fun i => tC (f i)) := fun h => hz ((Erdos634.Draft.LaczFormal.WN.mem_edgeSetP_iff f z).mpr h)
  obtain ⟨ε, hε, hlc⟩ := Erdos634.Draft.LaczFormal.WN.wind_locallyConstant (fun i => tC (f i)) (tC z) hzC
  refine Metric.mem_nhds_iff.mpr ⟨ε, hε, fun z' hz' => ?_⟩
  have hd : dist (tC z') (tC z) < ε := by rw [LinearIsometryEquiv.dist_map]; exact hz'
  obtain ⟨h1, h2⟩ := hlc (tC z') hd
  refine ⟨fun h => h1 ((Erdos634.Draft.LaczFormal.WN.mem_edgeSetP_iff f z').mp h), ?_⟩
  unfold windP at hw ⊢
  rw [h2]; exact hw

theorem interior_segment_empty (a b : Plane) : interior (segment ℝ a b) = ∅ := by
  by_cases hab : a = b
  · subst hab
    rw [segment_same]
    exact interior_singleton a
  · apply Set.eq_empty_of_forall_notMem
    intro x hx
    have hN : 0 < (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
      by_contra hle; push Not at hle
      apply hab
      have h0 : b 0 - a 0 = 0 := by nlinarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1)]
      have h1 : b 1 - a 1 = 0 := by nlinarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1)]
      ext j; fin_cases j
      · simp only [Fin.zero_eta]; linarith
      · simp only [Fin.mk_one]; linarith
    have hS : ∀ y ∈ segment ℝ a b, 0 ≤ oriP a b y := fun y hy => (oriP_seg_zero a b y hy).ge
    have := pos_of_interior a b hN _ hS x hx
    rw [oriP_seg_zero a b x (interior_subset hx)] at this
    exact lt_irrefl _ this

theorem interior_edgeSetP_empty {n : ℕ} [NeZero n] (f : Fin n → Plane) : interior (edgeSetP f) = ∅ := by
  have key : ∀ s : Finset (Fin n), interior (⋃ i ∈ s, segment ℝ (f i) (f (i + 1))) = ∅ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s _ ih =>
      have : (⋃ i ∈ insert a s, segment ℝ (f i) (f (i + 1))) = segment ℝ (f a) (f (a + 1)) ∪ ⋃ i ∈ s, segment ℝ (f i) (f (i + 1)) := by
        ext x; simp
      rw [this]
      have hc : IsClosed (⋃ i ∈ s, segment ℝ (f i) (f (i + 1))) :=
        isClosed_biUnion_finset (fun i _ => (isCompact_seg _ _).isClosed)
      rw [Set.union_comm, interior_union_isClosed_of_interior_empty hc (interior_segment_empty _ _)]
      exact ih
  have := key Finset.univ
  simpa [edgeSetP] using this

theorem open_sub_closure_diff (A N : Set Plane) (hA : IsOpen A) (hN : interior N = ∅) : A ⊆ closure (A \ N) := by
  intro z hz
  rw [mem_closure_iff]
  intro U hU hzU
  by_contra hcon
  have hsub : U ∩ A ⊆ N := by
    intro y hy
    by_contra hyN
    exact hcon ⟨y, hy.1, hy.2, hyN⟩
  have : z ∈ interior N := interior_maximal hsub (hU.inter hA) ⟨hzU, hz⟩
  rw [hN] at this
  exact this

end Erdos634.Draft.LaczFormal4E
