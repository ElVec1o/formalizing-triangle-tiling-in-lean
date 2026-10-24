import Erdos634.Draft.BeesonRF23A

/-!
# Maximal segments of a `Dissection`, step B: definition, existence through a segment, absorption, uniqueness

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Defs. 9-10, Lemma 25; 1206.1974 v7, Def. 10.x), Beeson-Zhang (arXiv 2604.01314, Def. 2.1), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`edgeUnion D` is the union of all tile edges.  `Seg D X Y`: a non-degenerate segment contained in `edgeUnion D`.  `MaxSeg D X Y`: a `Seg` that is maximal for inclusion among all `Seg`s.
* `exists_maxSeg_through`: every non-degenerate segment contained in `edgeUnion D` (in particular every tile edge) lies in a `MaxSeg`.
* `maxSeg_absorb`: a `MaxSeg` contains every `Seg` that shares a non-degenerate piece with it.
* `maxSeg_unique`: two `MaxSeg`s sharing a non-degenerate piece (e.g. a tile edge) have the same point set.
-/

open Set

namespace Erdos634.Draft.BeesonRF23

open Erdos634.Geometry

variable {N : ℕ}

theorem isCompact_seg (P Q : Plane) : IsCompact (segment ℝ P Q) := by
  have h := seg_lp P Q 0 1
  rw [lp_zero, lp_one] at h
  rw [h]; exact isCompact_uIcc.image (lp_cont P Q)

/-- The union of all tile edges. -/
def edgeUnion (D : Dissection N) : Set Plane := ⋃ e : Fin N × Fin 3, D.eSet e

/-- A non-degenerate segment contained in the union of the tile edges. -/
def Seg (D : Dissection N) (X Y : Plane) : Prop := X ≠ Y ∧ segment ℝ X Y ⊆ edgeUnion D

/-- A maximal segment of `D`: a segment in the union of the tile edges that no longer such segment contains strictly. -/
def MaxSeg (D : Dissection N) (X Y : Plane) : Prop :=
  Seg D X Y ∧ ∀ X' Y', Seg D X' Y' → segment ℝ X Y ⊆ segment ℝ X' Y' → segment ℝ X' Y' ⊆ segment ℝ X Y

theorem isCompact_edgeUnion (D : Dissection N) : IsCompact (edgeUnion D) :=
  isCompact_iUnion fun e => isCompact_seg _ _

theorem eSet_sub (D : Dissection N) (e : Fin N × Fin 3) : D.eSet e ⊆ edgeUnion D :=
  Set.subset_iUnion (fun e => D.eSet e) e

theorem eSet_eq (D : Dissection N) (e : Fin N × Fin 3) :
    D.eSet e = segment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) := rfl

theorem edge_ne (D : Dissection N) (e : Fin N × Fin 3) : (D.tile e.1).pts e.2 ≠ (D.tile e.1).pts (e.2 + 1) :=
  fun h => (by decide : ∀ m : Fin 3, m ≠ m + 1) e.2 ((D.tile e.1).indep.injective h)

theorem mem_uIcc' {a b z : ℝ} : z ∈ uIcc a b ↔ min a b ≤ z ∧ z ≤ max a b := Iff.rfl

theorem mem_seg_lp {P Q : Plane} (h : P ≠ Q) {a b t : ℝ} : lp P Q t ∈ segment ℝ (lp P Q a) (lp P Q b) ↔ t ∈ uIcc a b := by
  rw [seg_lp]
  constructor
  · rintro ⟨u, hu, hut⟩
    rwa [← lp_inj h hut]
  · intro ht; exact ⟨t, ht, rfl⟩

theorem seg_mono {P Q : Plane} {a b c d : ℝ} (h : uIcc a b ⊆ uIcc c d) :
    segment ℝ (lp P Q a) (lp P Q b) ⊆ segment ℝ (lp P Q c) (lp P Q d) := by
  rw [seg_lp, seg_lp]; exact image_mono h

theorem W_bdd {U : Set Plane} (hU : IsCompact U) (P Q : Plane) (hPQ : P ≠ Q) :
    IsClosed (lp P Q ⁻¹' U) ∧ BddAbove (lp P Q ⁻¹' U) ∧ BddBelow (lp P Q ⁻¹' U) := by
  refine ⟨hU.isClosed.preimage (lp_cont P Q), ?_⟩
  obtain ⟨R, hR⟩ := hU.isBounded.exists_norm_le
  have hv : 0 < ‖Q - P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hPQ.symm)
  have key : ∀ s ∈ lp P Q ⁻¹' U, |s| ≤ (R + ‖P‖) / ‖Q - P‖ := by
    intro s hs
    rw [le_div_iff₀ hv]
    have h1 : ‖lp P Q s‖ ≤ R := hR _ hs
    have h2 : ‖s • (Q - P)‖ ≤ ‖lp P Q s‖ + ‖P‖ := by
      have : s • (Q - P) = lp P Q s - P := by unfold lp; abel
      rw [this]; exact norm_sub_le _ _
    rw [norm_smul, Real.norm_eq_abs] at h2
    linarith
  refine ⟨⟨_, fun s hs => (le_abs_self s).trans (key s hs)⟩, ⟨-((R + ‖P‖) / ‖Q - P‖), fun s hs => ?_⟩⟩
  have := key s hs
  linarith [neg_abs_le s]

theorem uIcc_union {a b c d t z : ℝ} (h1 : t ∈ uIcc a b) (h2 : t ∈ uIcc c d)
    (hz1 : min (min a b) (min c d) ≤ z) (hz2 : z ≤ max (max a b) (max c d)) : z ∈ uIcc a b ∨ z ∈ uIcc c d := by
  rw [mem_uIcc'] at h1 h2
  simp only [mem_uIcc']
  rcases le_total z t with h | h
  · rcases min_le_iff.mp hz1 with h3 | h3
    · exact Or.inl ⟨h3, h.trans h1.2⟩
    · exact Or.inr ⟨h3, h.trans h2.2⟩
  · rcases le_max_iff.mp hz2 with h3 | h3
    · exact Or.inl ⟨h1.1.trans h, h3⟩
    · exact Or.inr ⟨h2.1.trans h, h3⟩

theorem exists_maxSeg_through {D : Dissection N} {P Q : Plane} (hPQ : P ≠ Q) (hS : segment ℝ P Q ⊆ edgeUnion D) :
    ∃ X Y, MaxSeg D X Y ∧ segment ℝ P Q ⊆ segment ℝ X Y := by
  obtain ⟨hc, hb1, hb2⟩ := W_bdd (isCompact_edgeUnion D) P Q hPQ
  have hPQ' : segment ℝ P Q = segment ℝ (lp P Q 0) (lp P Q 1) := by rw [lp_zero, lp_one]
  have h01 : Icc (0 : ℝ) 1 ⊆ lp P Q ⁻¹' edgeUnion D := by
    intro s hs
    apply hS
    rw [hPQ', seg_lp]
    exact ⟨s, by rwa [uIcc_of_le zero_le_one], rfl⟩
  obtain ⟨a, b, ha, hb, hab, hmax⟩ := maxInterval _ hc hb1 hb2 h01
  have hlt : a ≤ b := by linarith
  have hne : lp P Q a ≠ lp P Q b := fun h => by have := lp_inj hPQ h; linarith
  have hSeg : Seg D (lp P Q a) (lp P Q b) := ⟨hne, by
    rw [seg_lp]; rintro _ ⟨s, hs, rfl⟩; rw [uIcc_of_le hlt] at hs; exact hab hs⟩
  refine ⟨_, _, ⟨hSeg, ?_⟩, ?_⟩
  · intro X' Y' hS' hsub
    obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := ends_on_line hne ⟨a, rfl⟩ ⟨b, rfl⟩ hsub
    subst ha' hb'
    have hmA : a ∈ uIcc a' b' := (mem_seg_lp hPQ).mp (hsub (left_mem_segment ℝ _ _))
    have hmB : b ∈ uIcc a' b' := (mem_seg_lp hPQ).mp (hsub (right_mem_segment ℝ _ _))
    rw [mem_uIcc'] at hmA hmB
    have hSW : Icc (min a' b') (max a' b') ⊆ lp P Q ⁻¹' edgeUnion D := by
      intro z hz
      have : lp P Q z ∈ segment ℝ (lp P Q a') (lp P Q b') := (mem_seg_lp hPQ).mpr hz
      exact hS'.2 this
    obtain ⟨h1, h2⟩ := hmax (min a' b') (max a' b') (by linarith [hmA.1]) (by linarith [hmB.2]) hSW
    apply seg_mono
    intro z hz
    rw [mem_uIcc'] at hz
    rw [uIcc_of_le hlt]
    exact ⟨h1.trans hz.1, hz.2.trans h2⟩
  · rw [hPQ']
    apply seg_mono
    rw [uIcc_of_le zero_le_one, uIcc_of_le hlt]
    exact Icc_subset_Icc ha hb

theorem maxSeg_absorb {D : Dissection N} {X Y X' Y' P Q : Plane} (hM : MaxSeg D X Y) (hS' : Seg D X' Y') (hPQ : P ≠ Q)
    (hPX : segment ℝ P Q ⊆ segment ℝ X Y) (hPX' : segment ℝ P Q ⊆ segment ℝ X' Y') :
    segment ℝ X' Y' ⊆ segment ℝ X Y := by
  obtain ⟨hSeg, hmax⟩ := hM
  obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := ends_on_line hPQ ⟨0, (lp_zero P Q).symm⟩ ⟨1, (lp_one P Q).symm⟩ hPX
  obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := ends_on_line hPQ ⟨0, (lp_zero P Q).symm⟩ ⟨1, (lp_one P Q).symm⟩ hPX'
  have hP : P ∈ segment ℝ P Q := left_mem_segment ℝ _ _
  have hP1 : lp P Q 0 ∈ segment ℝ (lp P Q a) (lp P Q b) := by rw [lp_zero]; exact hPX hP
  have hP2 : lp P Q 0 ∈ segment ℝ (lp P Q a') (lp P Q b') := by rw [lp_zero]; exact hPX' hP
  have h0a : (0 : ℝ) ∈ uIcc a b := (mem_seg_lp hPQ).mp hP1
  have h0b : (0 : ℝ) ∈ uIcc a' b' := (mem_seg_lp hPQ).mp hP2
  set lo := min (min a b) (min a' b') with hlo
  set hi := max (max a b) (max a' b') with hhi
  have hab : a ≠ b := fun h => hSeg.1 (by rw [h])
  have hlh : lo < hi := by
    have h1 : lo ≤ min a b := min_le_left _ _
    have h2 : max a b ≤ hi := le_max_left _ _
    have h3 : min a b < max a b := by
      rcases lt_or_gt_of_ne hab with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]; exact h
      · rw [min_eq_right h.le, max_eq_left h.le]; exact h
    linarith
  have hZ : Seg D (lp P Q lo) (lp P Q hi) := ⟨fun h => by have := lp_inj hPQ h; linarith, by
    rw [seg_lp]
    rintro _ ⟨z, hz, rfl⟩
    rw [uIcc_of_le hlh.le] at hz
    have hz' := uIcc_union h0a h0b hz.1 hz.2
    rcases hz' with h | h
    · exact hSeg.2 ((mem_seg_lp hPQ).mpr h)
    · exact hS'.2 ((mem_seg_lp hPQ).mpr h)⟩
  have hsub : segment ℝ (lp P Q a) (lp P Q b) ⊆ segment ℝ (lp P Q lo) (lp P Q hi) := by
    apply seg_mono
    intro z hz
    rw [mem_uIcc'] at hz
    rw [uIcc_of_le hlh.le]
    exact ⟨(min_le_left _ _).trans hz.1, hz.2.trans (le_max_left _ _)⟩
  have hsub' : segment ℝ (lp P Q a') (lp P Q b') ⊆ segment ℝ (lp P Q lo) (lp P Q hi) := by
    apply seg_mono
    intro z hz
    rw [mem_uIcc'] at hz
    rw [uIcc_of_le hlh.le]
    exact ⟨(min_le_right _ _).trans hz.1, hz.2.trans (le_max_right _ _)⟩
  exact hsub'.trans (hmax _ _ hZ hsub)

/-- Two maximal segments sharing a non-degenerate piece have the same point set. -/
theorem maxSeg_unique {D : Dissection N} {X Y X' Y' P Q : Plane} (hM : MaxSeg D X Y) (hM' : MaxSeg D X' Y') (hPQ : P ≠ Q)
    (hPX : segment ℝ P Q ⊆ segment ℝ X Y) (hPX' : segment ℝ P Q ⊆ segment ℝ X' Y') :
    segment ℝ X Y = segment ℝ X' Y' :=
  Subset.antisymm (maxSeg_absorb hM' hM.1 hPQ hPX' hPX) (maxSeg_absorb hM hM'.1 hPQ hPX hPX')

/-- **Existence through a tile edge.** -/
theorem exists_maxSeg_edge (D : Dissection N) (e : Fin N × Fin 3) :
    ∃ X Y, MaxSeg D X Y ∧ D.eSet e ⊆ segment ℝ X Y :=
  exists_maxSeg_through (edge_ne D e) (eSet_sub D e)

/-- **Uniqueness through a tile edge.** -/
theorem maxSeg_edge_unique (D : Dissection N) (e : Fin N × Fin 3) {X Y X' Y' : Plane} (hM : MaxSeg D X Y)
    (hM' : MaxSeg D X' Y') (h : D.eSet e ⊆ segment ℝ X Y) (h' : D.eSet e ⊆ segment ℝ X' Y') :
    segment ℝ X Y = segment ℝ X' Y' :=
  maxSeg_unique hM hM' (edge_ne D e) h h'

end Erdos634.Draft.BeesonRF23

#print axioms Erdos634.Draft.BeesonRF23.exists_maxSeg_edge
#print axioms Erdos634.Draft.BeesonRF23.maxSeg_edge_unique
#print axioms Erdos634.Draft.BeesonRF23.maxSeg_absorb
