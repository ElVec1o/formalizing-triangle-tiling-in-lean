import Mathlib
import Erdos634.Draft.LaczFormal1990J
import Erdos634.RegionDissection
import Erdos634.CosetPropagation

/-!
# Laczkovich (Combinatorica 10 (1990), Thm 1/2; DCG 48 (2012), Lemma 3.9): direction group, part K (B2)

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990); DCG 48 (2012)), Beeson-Zhang.

Connectivity of the contact graph.  For a dissection of a CONVEX region, the graph on the tiles in which two
distinct tiles are adjacent when they share a segment of positive length is connected
(`reach_all`).  (The full-edge dual graph is not connected, cf. `DualGraph44`; contact along positive-length
segments is what is needed.)  Route: a convex region minus the finite vertex set is preconnected
(`preconnected_diff_finite`, via null lines); if the tiles split into two nonempty adjacency-closed classes,
the two unions of carriers are closed and cover, so they meet at a non-vertex point `p`; `local_contact`
turns `p` into a positive-length contact, contradicting closedness.
-/

namespace Erdos634.Laczkovich.L1990K

open Erdos634.Geometry Erdos634.Laczkovich.L1990G Erdos634.Laczkovich.L1990H Erdos634.Laczkovich.L1990I
open Erdos634.Laczkovich.L1990J Erdos634.RegionDissection MeasureTheory

theorem line_null {a w : Plane} (hw : w ≠ 0) : volume {z : Plane | cross w (z - a) = 0} = 0 := by
  let φ : Plane →ₗ[ℝ] ℝ :=
    { toFun := fun z => cross w z
      map_add' := fun u v => cross_add_right w u v
      map_smul' := fun c u => by simpa using cross_smul_right c w u }
  have hker : (LinearMap.ker φ) ≠ ⊤ := by
    intro h
    have hz : φ (EuclideanSpace.single (0 : Fin 2) (-(w 1)) + EuclideanSpace.single (1 : Fin 2) (w 0)) = 0 := by
      have : EuclideanSpace.single (0 : Fin 2) (-(w 1)) + EuclideanSpace.single (1 : Fin 2) (w 0)
          ∈ LinearMap.ker φ := by rw [h]; trivial
      exact this
    have hpos := normSq_pos hw
    have : φ (EuclideanSpace.single (0 : Fin 2) (-(w 1)) + EuclideanSpace.single (1 : Fin 2) (w 0))
        = dot w w := by
      simp [φ, cross, dot]
    rw [this] at hz
    exact hpos.ne' hz
  have h0 : volume ((LinearMap.ker φ : Submodule ℝ Plane) : Set Plane) = 0 :=
    Measure.addHaar_submodule volume _ hker
  have hset : {z : Plane | cross w (z - a) = 0}
      = (fun z => z + (-a)) ⁻¹' ((LinearMap.ker φ : Submodule ℝ Plane) : Set Plane) := by
    ext z
    simp [φ, sub_eq_add_neg]
  rw [hset, measure_preimage_add_right]
  exact h0

theorem exists_not_mem_null {U B : Set Plane} (hU : IsOpen U) (hne : U.Nonempty) (hB : volume B = 0) :
    ∃ z ∈ U, z ∉ B := by
  by_contra hc
  push_neg at hc
  have hpos : 0 < volume U := hU.measure_pos volume hne
  have := measure_mono (μ := volume) (show U ⊆ B from hc)
  rw [hB] at this
  exact absurd (lt_of_lt_of_le hpos this) (lt_irrefl _)

theorem preconnected_diff_finite {R : Set Plane} (hR : Convex ℝ R) (hint : (interior R).Nonempty)
    {V : Set Plane} (hV : V.Finite) : IsPreconnected (R \ V) := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  set B : Set Plane := ⋃ v ∈ V, ({z | cross (v - x) (z - x) = 0} ∪ {z | cross (v - y) (z - y) = 0}) with hB
  have hBnull : volume B = 0 := by
    rw [hB, measure_biUnion_null_iff hV.countable]
    intro v hv
    have hvx : v - x ≠ 0 := sub_ne_zero.mpr (fun h => hx.2 (h ▸ hv))
    have hvy : v - y ≠ 0 := sub_ne_zero.mpr (fun h => hy.2 (h ▸ hv))
    exact measure_union_null (line_null hvx) (line_null hvy)
  obtain ⟨z, hzU, hzB⟩ := exists_not_mem_null isOpen_interior hint hBnull
  have hzR : z ∈ R := interior_subset hzU
  refine ⟨segment ℝ x z ∪ segment ℝ z y, ?_, Or.inl (left_mem_segment ℝ x z),
    Or.inr (right_mem_segment ℝ z y), ?_⟩
  · intro w hw
    have wR : w ∈ R := by
      rcases hw with h | h
      · exact hR.segment_subset hx.1 hzR h
      · exact hR.segment_subset hzR hy.1 h
    refine ⟨wR, fun hwV => ?_⟩
    apply hzB
    rw [hB, Set.mem_iUnion₂]
    refine ⟨w, hwV, ?_⟩
    rcases hw with h | h
    · left
      rw [segment_eq_image'] at h
      obtain ⟨s, _, rfl⟩ := h
      show cross (x + s • (z - x) - x) (z - x) = 0
      simp [cross]; ring
    · right
      rw [segment_symm, segment_eq_image'] at h
      obtain ⟨s, _, rfl⟩ := h
      show cross (y + s • (z - y) - y) (z - y) = 0
      simp [cross]; ring
  · exact IsPreconnected.union z (right_mem_segment ℝ x z) (left_mem_segment ℝ z y)
      (convex_segment x z).isPreconnected (convex_segment z y).isPreconnected

/-- Adjacency: two distinct tiles sharing a segment of positive length. -/
def Adj {N : ℕ} (R : RegionDissection N) (i j : Fin N) : Prop :=
  i ≠ j ∧ ∃ x y : Plane, x ≠ y ∧ segment ℝ x y ⊆ (R.tile i).carrier ∩ (R.tile j).carrier

theorem Adj.symm' {N : ℕ} {R : RegionDissection N} {i j : Fin N} (h : Adj R i j) : Adj R j i := by
  obtain ⟨hij, x, y, hxy, hs⟩ := h
  exact ⟨hij.symm, x, y, hxy, fun z hz => ⟨(hs hz).2, (hs hz).1⟩⟩

theorem reach_all {N : ℕ} (R : RegionDissection N) (hconv : Convex ℝ R.region) (i₀ j : Fin N) :
    Erdos634.CosetPropagation.Reach (Adj R) i₀ j := by
  classical
  by_contra hj
  set A : Set (Fin N) := {i | Erdos634.CosetPropagation.Reach (Adj R) i₀ i} with hA
  set V : Set Plane := ⋃ i, Set.range (R.tile i).pts with hV
  have hVfin : V.Finite := Set.finite_iUnion (fun i => Set.finite_range _)
  set KA : Set Plane := ⋃ i ∈ A, (R.tile i).carrier with hKA
  set KB : Set Plane := ⋃ i ∈ Aᶜ, (R.tile i).carrier with hKB
  have hKAc : IsClosed KA := (Set.toFinite A).isClosed_biUnion (fun i _ => (R.tile i).isCompact.isClosed)
  have hKBc : IsClosed KB := (Set.toFinite Aᶜ).isClosed_biUnion (fun i _ => (R.tile i).isCompact.isClosed)
  have hi₀ : i₀ ∈ A := Erdos634.CosetPropagation.Reach.refl i₀
  have hjA : j ∈ Aᶜ := hj
  have hint : (interior R.region).Nonempty :=
    ⟨_, (R.tile_interior_subset i₀) (R.tile i₀).interior_nonempty.some_mem⟩
  have hpre := preconnected_diff_finite hconv hint hVfin
  have hcover : R.region \ V ⊆ KA ∪ KB := by
    intro p hp
    have : p ∈ ⋃ i, (R.tile i).carrier := by rw [R.covers]; exact hp.1
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp this
    by_cases hiA : i ∈ A
    · left; exact Set.mem_biUnion hiA hi
    · right; exact Set.mem_biUnion hiA hi
  have hmeet : ∃ p ∈ R.region \ V, p ∈ KA ∧ p ∈ KB := by
    by_contra hnone
    push_neg at hnone
    have hsubR : ∀ i, (R.tile i).carrier ⊆ R.region := fun i => by
      rw [← R.covers]; exact Set.subset_iUnion (fun k => (R.tile k).carrier) i
    have hfree : ∀ i, ∃ q ∈ (R.tile i).carrier, q ∉ V := by
      intro i
      obtain ⟨q, hq, hqV⟩ := exists_not_mem_null isOpen_interior (R.tile i).interior_nonempty
        (hVfin.measure_zero volume)
      exact ⟨q, interior_subset hq, hqV⟩
    have := hpre (KBᶜ) (KAᶜ) hKBc.isOpen_compl hKAc.isOpen_compl
      (by
        intro p hp
        by_cases hpA : p ∈ KA
        · left; exact fun hpB => hnone p hp hpA hpB
        · right; exact hpA)
      (by
        obtain ⟨q, hq, hqV⟩ := hfree i₀
        have hqKA : q ∈ KA := Set.mem_biUnion hi₀ hq
        exact ⟨q, ⟨hsubR i₀ hq, hqV⟩, fun hqB => hnone q ⟨hsubR i₀ hq, hqV⟩ hqKA hqB⟩)
      (by
        obtain ⟨q, hq, hqV⟩ := hfree j
        have hqKB : q ∈ KB := Set.mem_biUnion hjA hq
        exact ⟨q, ⟨hsubR j hq, hqV⟩, fun hqA => hnone q ⟨hsubR j hq, hqV⟩ hqA hqKB⟩)
    obtain ⟨p, hp, hpB, hpA⟩ := this
    rcases hcover hp with h | h
    · exact hpA h
    · exact hpB h
  obtain ⟨p, hpsV, hpA, hpB⟩ := hmeet
  obtain ⟨i, hiA, hpi⟩ := Set.mem_iUnion₂.mp hpA
  obtain ⟨k, hkA, hpk⟩ := Set.mem_iUnion₂.mp hpB
  have hik : i ≠ k := fun h => hkA (h ▸ hiA)
  have hvert : ∀ m (a : Fin 3), p ≠ (R.tile m).pts a := by
    intro m a h
    exact hpsV.2 (Set.mem_iUnion.mpr ⟨m, ⟨a, h.symm⟩⟩)
  obtain ⟨x, y, hxy, hseg⟩ := local_contact (R.interiors_disjoint hik) hpi hpk (hvert i) (hvert k)
  have hadj : Adj R i k := ⟨hik, x, y, hxy, hseg⟩
  exact hkA (Erdos634.CosetPropagation.Reach.step hiA (Or.inl hadj))

end Erdos634.Laczkovich.L1990K
