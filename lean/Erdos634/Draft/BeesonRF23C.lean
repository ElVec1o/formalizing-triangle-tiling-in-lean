import Erdos634.Draft.BeesonRF23B

/-!
# Maximal segments of a `Dissection`, step C: endpoints are tile vertices; the partition of the tile edges among maximal segments

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Defs. 9-10, Lemma 25; 1206.1974 v7, Def. 10.x), Beeson-Zhang (arXiv 2604.01314, Def. 2.1), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

* `maxSeg_endpoints_vert`: both endpoints of a `MaxSeg` are vertices of tiles (a point of the segment just after the endpoint lies on a tile edge of the line by a finiteness argument,
  and that edge cannot stick out past the endpoint by maximality).
* `msOf D e`: the point set of the (unique) maximal segment through the tile edge `e`; `msOf_eq_of_sub`: an edge inside it has the same maximal segment;
  `inter_subsingleton_of_ne`: tile edges with different maximal segments meet in at most a point; `sum_by_class`: every sum over tile edges splits by maximal segment.
-/

open Set Filter Topology
open scoped Classical

namespace Erdos634.Draft.BeesonRF23

open Erdos634.Geometry

variable {N : ℕ}

theorem lp_mem_seg (P Q : Plane) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : lp P Q t ∈ segment ℝ P Q :=
  ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, by unfold lp; module⟩

theorem mem_seg_param {X Y Z : Plane} (h : Z ∈ segment ℝ X Y) : ∃ t : ℝ, Z = lp X Y t := by
  obtain ⟨a, b, -, -, hab, rfl⟩ := h
  obtain rfl : a = 1 - b := by linarith
  exact ⟨b, by unfold lp; module⟩

/-- `X` is a vertex of some tile. -/
def TileVert (D : Dissection N) (X : Plane) : Prop := ∃ i k, (D.tile i).pts k = X

theorem maxSeg_symm {D : Dissection N} {X Y : Plane} (h : MaxSeg D X Y) : MaxSeg D Y X := by
  refine ⟨⟨h.1.1.symm, by rw [segment_symm]; exact h.1.2⟩, fun X' Y' hs hsub => ?_⟩
  rw [segment_symm ℝ Y X] at hsub ⊢
  exact h.2 X' Y' hs hsub

theorem exists_edge_at_start (D : Dissection N) {X Y : Plane} (h : Seg D X Y) :
    ∃ e : Fin N × Fin 3, X ∈ D.eSet e ∧ ∃ t : ℝ, 0 < t ∧ lp X Y t ∈ D.eSet e := by
  by_contra hcon
  have hcon' : ∀ e, X ∈ D.eSet e → ∀ t : ℝ, 0 < t → lp X Y t ∉ D.eSet e :=
    fun e he t ht hmem => hcon ⟨e, he, t, ht, hmem⟩
  have hev : ∀ e : Fin N × Fin 3, ∀ᶠ t in 𝓝[>] (0 : ℝ), lp X Y t ∉ D.eSet e := by
    intro e
    have hcl : IsClosed (lp X Y ⁻¹' D.eSet e) := (isCompact_seg _ _).isClosed.preimage (lp_cont X Y)
    by_cases h0 : X ∈ D.eSet e
    · exact eventually_nhdsWithin_of_forall (fun t ht => hcon' e h0 t ht)
    · have h0' : (0 : ℝ) ∉ lp X Y ⁻¹' D.eSet e := by
        intro hm; apply h0; simpa [lp_zero] using hm
      have h1 : (lp X Y ⁻¹' D.eSet e)ᶜ ∈ 𝓝 (0 : ℝ) := hcl.isOpen_compl.mem_nhds h0'
      exact Filter.Eventually.filter_mono nhdsWithin_le_nhds h1
  have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ e : Fin N × Fin 3, lp X Y t ∉ D.eSet e := Filter.eventually_all.mpr hev
  obtain ⟨t, ht1, ht2⟩ := (hall.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hmem : lp X Y t ∈ edgeUnion D := h.2 (lp_mem_seg X Y ⟨ht2.1.le, ht2.2.le⟩)
  obtain ⟨e, he⟩ := Set.mem_iUnion.mp hmem
  exact ht1 e he

theorem maxSeg_left_vert {D : Dissection N} {X Y : Plane} (h : MaxSeg D X Y) : TileVert D X := by
  obtain ⟨e, hXe, t, ht, hte⟩ := exists_edge_at_start D h.1
  set A := (D.tile e.1).pts e.2 with hA
  set B := (D.tile e.1).pts (e.2 + 1) with hB
  by_contra hnv
  have hXA : X ≠ A := fun hh => hnv ⟨e.1, e.2, hh.symm⟩
  have hXB : X ≠ B := fun hh => hnv ⟨e.1, e.2 + 1, hh.symm⟩
  have hXY : X ≠ Y := h.1.1
  have hZX : lp X Y t ≠ X := by
    intro hh
    have : lp X Y t = lp X Y 0 := by rw [hh, lp_zero]
    have := lp_inj hXY this
    linarith
  have hsub : segment ℝ X (lp X Y t) ⊆ segment ℝ A B :=
    (convex_segment A B).segment_subset hXe hte
  obtain ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ := ends_on_line hZX.symm ⟨0, (lp_zero X Y).symm⟩ ⟨t, rfl⟩ hsub
  have hXm : lp X Y 0 ∈ segment ℝ (lp X Y u) (lp X Y w) := by rw [lp_zero, ← hu, ← hw]; exact hXe
  have h0 : (0 : ℝ) ∈ uIcc u w := (mem_seg_lp hXY).mp hXm
  rw [mem_uIcc'] at h0
  have hu0 : u ≠ 0 := fun hh => hXA (by rw [hu, hh, lp_zero])
  have hw0 : w ≠ 0 := fun hh => hXB (by rw [hw, hh, lp_zero])
  have hmin : min u w < 0 := by
    rcases min_choice u w with hh | hh
    · rw [hh]; exact lt_of_le_of_ne (hh ▸ h0.1) hu0
    · rw [hh]; exact lt_of_le_of_ne (hh ▸ h0.1) hw0
  set s := min u w with hs
  have hSeg : Seg D (lp X Y s) (lp X Y 1) := by
    refine ⟨fun hh => by have := lp_inj hXY hh; linarith, ?_⟩
    rw [seg_lp]
    rintro _ ⟨r, hr, rfl⟩
    rw [uIcc_of_le (by linarith)] at hr
    by_cases hr0 : r ≤ 0
    · have hrm : lp X Y r ∈ segment ℝ (lp X Y u) (lp X Y w) := by
        rw [mem_seg_lp hXY, mem_uIcc']
        exact ⟨hr.1, hr0.trans h0.2⟩
      rw [← hu, ← hw] at hrm
      exact eSet_sub D e hrm
    · push Not at hr0
      exact h.1.2 (lp_mem_seg X Y ⟨hr0.le, hr.2⟩)
  have hXYs : segment ℝ X Y = segment ℝ (lp X Y 0) (lp X Y 1) := by rw [lp_zero, lp_one]
  have hincl : segment ℝ X Y ⊆ segment ℝ (lp X Y s) (lp X Y 1) := by
    rw [hXYs]
    apply seg_mono
    rw [uIcc_of_le zero_le_one, uIcc_of_le (by linarith)]
    exact Icc_subset_Icc hmin.le le_rfl
  have key := h.2 _ _ hSeg hincl
  have hs1 : lp X Y s ∈ segment ℝ X Y := key (left_mem_segment ℝ _ _)
  rw [hXYs, mem_seg_lp hXY, uIcc_of_le zero_le_one] at hs1
  linarith [hs1.1]

theorem maxSeg_endpoints_vert {D : Dissection N} {X Y : Plane} (h : MaxSeg D X Y) : TileVert D X ∧ TileVert D Y :=
  ⟨maxSeg_left_vert h, maxSeg_left_vert (maxSeg_symm h)⟩

/-! ### the partition -/

/-- A point set which is the segment of some maximal segment of `D`. -/
def IsMaxSet (D : Dissection N) (S : Set Plane) : Prop := ∃ X Y, MaxSeg D X Y ∧ S = segment ℝ X Y

theorem edge_exists_maxSet (D : Dissection N) (e : Fin N × Fin 3) : ∃ S, IsMaxSet D S ∧ D.eSet e ⊆ S := by
  obtain ⟨X, Y, h, hs⟩ := exists_maxSeg_edge D e
  exact ⟨_, ⟨X, Y, h, rfl⟩, hs⟩

theorem maxSet_edge_unique {D : Dissection N} {e : Fin N × Fin 3} {S S' : Set Plane} (hS : IsMaxSet D S)
    (hS' : IsMaxSet D S') (h : D.eSet e ⊆ S) (h' : D.eSet e ⊆ S') : S = S' := by
  obtain ⟨X, Y, hM, rfl⟩ := hS
  obtain ⟨X', Y', hM', rfl⟩ := hS'
  exact maxSeg_edge_unique D e hM hM' h h'

/-- The point set of the maximal segment through the tile edge `e`. -/
noncomputable def msOf (D : Dissection N) (e : Fin N × Fin 3) : Set Plane := Classical.choose (edge_exists_maxSet D e)

theorem msOf_spec (D : Dissection N) (e : Fin N × Fin 3) : IsMaxSet D (msOf D e) ∧ D.eSet e ⊆ msOf D e :=
  Classical.choose_spec (edge_exists_maxSet D e)

theorem msOf_eq {D : Dissection N} {e : Fin N × Fin 3} {S : Set Plane} (hS : IsMaxSet D S) (h : D.eSet e ⊆ S) :
    msOf D e = S :=
  maxSet_edge_unique (msOf_spec D e).1 hS (msOf_spec D e).2 h

/-- **Partition.**  Every tile edge lies in exactly one maximal segment. -/
theorem edge_in_unique_maxSet (D : Dissection N) (e : Fin N × Fin 3) :
    ∃! S, IsMaxSet D S ∧ D.eSet e ⊆ S :=
  ⟨msOf D e, msOf_spec D e, fun S hS => (msOf_eq hS.1 hS.2).symm⟩

theorem msOf_eq_of_sub {D : Dissection N} {e e' : Fin N × Fin 3} (h : D.eSet e' ⊆ msOf D e) : msOf D e' = msOf D e :=
  msOf_eq (msOf_spec D e).1 h

theorem msOf_eq_of_two_pts {D : Dissection N} {e e' : Fin N × Fin 3} {P Q : Plane} (hPQ : P ≠ Q)
    (hP : P ∈ D.eSet e ∧ P ∈ D.eSet e') (hQ : Q ∈ D.eSet e ∧ Q ∈ D.eSet e') : msOf D e = msOf D e' := by
  obtain ⟨X, Y, hM, hS⟩ := (msOf_spec D e).1
  obtain ⟨X', Y', hM', hS'⟩ := (msOf_spec D e').1
  have h1 : segment ℝ P Q ⊆ msOf D e :=
    ((convex_segment _ _).segment_subset hP.1 hQ.1).trans (msOf_spec D e).2
  have h2 : segment ℝ P Q ⊆ msOf D e' :=
    ((convex_segment _ _).segment_subset hP.2 hQ.2).trans (msOf_spec D e').2
  rw [hS] at h1
  rw [hS'] at h2
  rw [hS, hS']
  exact maxSeg_unique hM hM' hPQ h1 h2

/-- Tile edges on different maximal segments meet in at most one point. -/
theorem inter_subsingleton_of_ne {D : Dissection N} {e e' : Fin N × Fin 3} (h : msOf D e ≠ msOf D e') :
    (D.eSet e ∩ D.eSet e').Subsingleton := by
  intro p hp q hq
  by_contra hpq
  exact h (msOf_eq_of_two_pts hpq ⟨hp.1, hp.2⟩ ⟨hq.1, hq.2⟩)

/-- Every sum over a set of tile edges splits by maximal segment. -/
theorem sum_by_class {M : Type*} [AddCommMonoid M] (D : Dissection N) (T : Finset (Fin N × Fin 3)) (g : Fin N × Fin 3 → M) :
    ∑ e ∈ T, g e = ∑ S ∈ Finset.univ.image (msOf D), ∑ e ∈ T.filter (fun e => msOf D e = S), g e :=
  (Finset.sum_fiberwise_of_maps_to (fun e _ => Finset.mem_image_of_mem _ (Finset.mem_univ e)) g).symm

end Erdos634.Draft.BeesonRF23

#print axioms Erdos634.Draft.BeesonRF23.maxSeg_endpoints_vert
#print axioms Erdos634.Draft.BeesonRF23.edge_in_unique_maxSet
#print axioms Erdos634.Draft.BeesonRF23.inter_subsingleton_of_ne
#print axioms Erdos634.Draft.BeesonRF23.sum_by_class
