import Mathlib
import Erdos634.Draft.L1990NC2E
import Erdos634.Draft.L1990Thm1F

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 1 -- non-convex part NC2-F: abscissas for a polygonal region

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 1), Beeson-Zhang.

`PolyHyp R P Q`: the frontier of the region of the dissection `R` is exactly the union of the edges `[P i, Q i]` (nondegenerate,
meeting pairwise only in endpoints), every edge endpoint is a tile vertex, and the region minus any finite set is preconnected.
The two fields `vert` (every polygon vertex is a tile vertex: angle sum at a corner) and `pre` (connectivity of the
polygon minus finitely many points) are not proved in this file, but they ARE proved for every simple loop with proper corners
in `L1990NC3A..K` (`L1990NC3I.vert_of_corner`, `L1990NC3D.loopRegion_goodP`; assembled in `L1990NC3J.polyHyp_of_simpleLoop`);
STATUS updated 2026-10-24.  The final theorem, with no `PolyHyp` hypothesis, is `L1990NC3.laczkovich1990_thm1_simplePolygon`.
Background: `internal working notes`.
-/

namespace Erdos634.Laczkovich.L1990NC2

open MeasureTheory Set Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection Erdos634.DissectionMap
open Erdos634.Laczkovich.L1990F2 Erdos634.Laczkovich.L1990F3 Erdos634.Laczkovich.L1990F6b
open Erdos634.Laczkovich.L1990T1D Erdos634.Laczkovich.L1990T1F Erdos634.Laczkovich.L1990NC
open Erdos634.Laczkovich.L1990A (DirOK lcot)

theorem continuous_mkPt_left (y : ℝ) : Continuous (fun x : ℝ => mkPt x y) := by
  unfold mkPt
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_id
  · exact continuous_const

structure PolyHyp {N : ℕ} (R : RegionDissection N) {ι : Type} [Fintype ι] (P Q : ι → Plane) : Prop where
  nonempty : Nonempty ι
  nd : ∀ i, P i ≠ Q i
  seg_front : ∀ i, segment ℝ (P i) (Q i) ⊆ frontier R.region
  front : frontier R.region ⊆ ⋃ i, segment ℝ (P i) (Q i)
  meet : ∀ i j z, i ≠ j → z ∈ segment ℝ (P i) (Q i) → z ∈ segment ℝ (P j) (Q j) → z = P i ∨ z = Q i
  vert : ∀ i, (∃ (t : Fin N) (k : Fin 3), (R.tile t).pts k = P i) ∧ (∃ (t : Fin N) (k : Fin 3), (R.tile t).pts k = Q i)
  pre : ∀ V : Set Plane, V.Finite → IsPreconnected (R.region \ V)

variable {N : ℕ} {ι : Type} [Fintype ι] {R : RegionDissection N} {P Q : ι → Plane}

theorem PolyHyp.absc_P (h : PolyHyp R P Q) (i : ι) : P i 0 ∈ absc R := by
  obtain ⟨t, k, hk⟩ := (h.vert i).1
  rw [← hk]; exact mem_absc R t k

theorem PolyHyp.absc_Q (h : PolyHyp R P Q) (i : ι) : Q i 0 ∈ absc R := by
  obtain ⟨t, k, hk⟩ := (h.vert i).2
  rw [← hk]; exact mem_absc R t k

theorem region_ge_min (R : RegionDissection N) (hne : (absc R).Nonempty) :
    ∀ p ∈ R.region, (absc R).min' hne ≤ p 0 := by
  intro p hp
  rw [← R.covers] at hp
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
  have : (R.tile j).carrier ⊆ {p : Plane | (absc R).min' hne ≤ p 0} := by
    apply convexHull_min
    · rintro _ ⟨k, rfl⟩; exact Finset.min'_le _ _ (mem_absc R j k)
    · have : IsLinearMap ℝ (fun p : Plane => p 0) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      exact convex_halfSpace_ge this _
  exact this hj

theorem region_le_max (R : RegionDissection N) (hne : (absc R).Nonempty) :
    ∀ p ∈ R.region, p 0 ≤ (absc R).max' hne := by
  intro p hp
  rw [← R.covers] at hp
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
  have : (R.tile j).carrier ⊆ {p : Plane | p 0 ≤ (absc R).max' hne} := by
    apply convexHull_min
    · rintro _ ⟨k, rfl⟩; exact Finset.le_max' _ _ (mem_absc R j k)
    · have : IsLinearMap ℝ (fun p : Plane => p 0) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      exact convex_halfSpace_le this _
  exact this hj

/-- The leftmost tile vertex lies on the frontier. -/
theorem min_vertex_frontier (R : RegionDissection N) (hne : (absc R).Nonempty) {w : Plane} (hwZ : w ∈ R.region)
    (hw : w 0 = (absc R).min' hne) : w ∈ frontier R.region := by
  refine ⟨(region_isClosed_gen R).closure_eq.symm ▸ subset_closure hwZ, fun hint => ?_⟩
  have hopen : IsOpen ((fun t : ℝ => mkPt (w 0 + t) (w 1)) ⁻¹' interior R.region) :=
    isOpen_interior.preimage ((continuous_mkPt_left (w 1)).comp (continuous_const.add continuous_id))
  have h0 : (0 : ℝ) ∈ (fun t : ℝ => mkPt (w 0 + t) (w 1)) ⁻¹' interior R.region := by
    simpa [mkPt_eta] using hint
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 h0
  have hmem : (-(ε / 2)) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith
  have := interior_subset (hball hmem)
  have h2 := region_ge_min R hne _ this
  simp only [mkPt_zero] at h2
  linarith

theorem max_vertex_frontier (R : RegionDissection N) (hne : (absc R).Nonempty) {w : Plane} (hwZ : w ∈ R.region)
    (hw : w 0 = (absc R).max' hne) : w ∈ frontier R.region := by
  refine ⟨(region_isClosed_gen R).closure_eq.symm ▸ subset_closure hwZ, fun hint => ?_⟩
  have hopen : IsOpen ((fun t : ℝ => mkPt (w 0 + t) (w 1)) ⁻¹' interior R.region) :=
    isOpen_interior.preimage ((continuous_mkPt_left (w 1)).comp (continuous_const.add continuous_id))
  have h0 : (0 : ℝ) ∈ (fun t : ℝ => mkPt (w 0 + t) (w 1)) ⁻¹' interior R.region := by
    simpa [mkPt_eta] using hint
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 h0
  have hmem : (ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
  have := interior_subset (hball hmem)
  have h2 := region_le_max R hne _ this
  simp only [mkPt_zero] at h2
  linarith

theorem PolyHyp.min_in_F (h : PolyHyp R P Q) (F : Subfield ℝ) (hv : ∀ i, P i 0 ∈ F ∧ Q i 0 ∈ F)
    (hne : (absc R).Nonempty) : (absc R).min' hne ∈ F := by
  obtain ⟨i, k, hik⟩ := (mem_absc_iff R _).1 (Finset.min'_mem (absc R) hne)
  have hwZ : (R.tile i).pts k ∈ R.region := tile_vertex_mem_region R i k
  have hfr := min_vertex_frontier R hne hwZ hik
  obtain ⟨e, he⟩ := Set.mem_iUnion.1 (h.front hfr)
  obtain ⟨t, ht0, ht1, h0, _⟩ := seg_coords he
  have hP := Finset.min'_le _ _ (h.absc_P e)
  have hQ := Finset.min'_le _ _ (h.absc_Q e)
  set m := (absc R).min' hne
  have : P e 0 = m ∨ Q e 0 = m := by
    by_contra hc
    push_neg at hc
    have hP' : m < P e 0 := lt_of_le_of_ne hP (Ne.symm hc.1)
    have hQ' : m < Q e 0 := lt_of_le_of_ne hQ (Ne.symm hc.2)
    rcases le_total t (1 / 2) with htt | htt
    · nlinarith [mul_nonneg ht0 (sub_nonneg.2 hQ), mul_nonneg (show (0 : ℝ) ≤ 1 / 2 - t by linarith) (sub_nonneg.2 hP)]
    · nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hP), mul_nonneg (show (0 : ℝ) ≤ t - 1 / 2 by linarith) (sub_nonneg.2 hQ)]
  rcases this with h1 | h1
  · rw [← h1]; exact (hv e).1
  · rw [← h1]; exact (hv e).2

theorem PolyHyp.max_in_F (h : PolyHyp R P Q) (F : Subfield ℝ) (hv : ∀ i, P i 0 ∈ F ∧ Q i 0 ∈ F)
    (hne : (absc R).Nonempty) : (absc R).max' hne ∈ F := by
  obtain ⟨i, k, hik⟩ := (mem_absc_iff R _).1 (Finset.max'_mem (absc R) hne)
  have hwZ : (R.tile i).pts k ∈ R.region := tile_vertex_mem_region R i k
  have hfr := max_vertex_frontier R hne hwZ hik
  obtain ⟨e, he⟩ := Set.mem_iUnion.1 (h.front hfr)
  obtain ⟨t, ht0, ht1, h0, _⟩ := seg_coords he
  have hP := Finset.le_max' _ _ (h.absc_P e)
  have hQ := Finset.le_max' _ _ (h.absc_Q e)
  set m := (absc R).max' hne
  have : P e 0 = m ∨ Q e 0 = m := by
    by_contra hc
    push_neg at hc
    have hP' : P e 0 < m := lt_of_le_of_ne hP hc.1
    have hQ' : Q e 0 < m := lt_of_le_of_ne hQ hc.2
    rcases le_total t (1 / 2) with htt | htt
    · nlinarith [mul_nonneg ht0 (sub_nonneg.2 hQ), mul_nonneg (show (0 : ℝ) ≤ 1 / 2 - t by linarith) (sub_nonneg.2 hP)]
    · nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hP), mul_nonneg (show (0 : ℝ) ≤ t - 1 / 2 by linarith) (sub_nonneg.2 hQ)]
  rcases this with h1 | h1
  · rw [← h1]; exact (hv e).1
  · rw [← h1]; exact (hv e).2

end Erdos634.Laczkovich.L1990NC2

#print axioms Erdos634.Laczkovich.L1990NC2.PolyHyp.min_in_F
#print axioms Erdos634.Laczkovich.L1990NC2.PolyHyp.max_in_F
