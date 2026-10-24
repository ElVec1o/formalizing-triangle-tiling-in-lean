import Mathlib
import Erdos634.Draft.L1990NC3E

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 1 -- non-convex part NC3-F: `frontier (loopRegion P) = edgeSetP P.v`

NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4; Combinatorica 10 (1990), Thm 1), Beeson-Zhang.

`frontier_loopRegion_eq`: for an injective simple polygon, the frontier of its region is exactly the union of its edges.
Edge points are approximated by open-edge points lying on no other edge (`openEdge_other`), where `openEdge_not_interior` applies.
-/

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4E
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

namespace Erdos634.Laczkovich.L1990NC3

theorem mem_seg_param {a b : Plane} {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : a + s • (b - a) ∈ segment ℝ a b := by
  rw [segment_eq_image']; exact ⟨s, ⟨h0, h1⟩, rfl⟩

theorem openEdge_other {n : ℕ} [NeZero n] (P : SimpleLoop n) (i : Fin n) (hd : P.v (i + 1) ≠ P.v i) {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (j : Fin n) (hj : j ≠ i) :
    P.v i + s • (P.v (i + 1) - P.v i) ∉ segment ℝ (P.v j) (P.v (j + 1)) := by
  intro hxj
  have hxi := mem_seg_param (a := P.v i) (b := P.v (i + 1)) hs.le hs1.le
  have hdne : P.v (i + 1) - P.v i ≠ 0 := sub_ne_zero.mpr hd
  by_cases h1 : j = i + 1
  · subst h1
    have hmem : P.v i + s • (P.v (i + 1) - P.v i) ∈ segment ℝ (P.v i) (P.v (i + 1)) ∩ segment ℝ (P.v (i + 1)) (P.v (i + 2)) := by
      refine ⟨hxi, ?_⟩
      have e : i + 1 + 1 = i + 2 := by rw [add_assoc, one_add_one_eq_two]
      rw [← e]; exact hxj
    rw [P.adj i] at hmem
    have hx : P.v i + s • (P.v (i + 1) - P.v i) = P.v i + (1 : ℝ) • (P.v (i + 1) - P.v i) := by
      rw [one_smul]; simpa using hmem
    have := smul_left_injective ℝ hdne (add_left_cancel hx)
    linarith
  by_cases h2 : j + 1 = i
  · have hmem : P.v i + s • (P.v (i + 1) - P.v i) ∈ segment ℝ (P.v j) (P.v (j + 1)) ∩ segment ℝ (P.v (j + 1)) (P.v (j + 2)) := by
      refine ⟨hxj, ?_⟩
      have e : j + 2 = i + 1 := by rw [← h2, add_assoc, one_add_one_eq_two]
      rw [e, h2]; exact hxi
    rw [P.adj j] at hmem
    have hx : P.v i + s • (P.v (i + 1) - P.v i) = P.v i + (0 : ℝ) • (P.v (i + 1) - P.v i) := by
      rw [zero_smul, add_zero]; simpa [h2] using hmem
    have := smul_left_injective ℝ hdne (add_left_cancel hx)
    linarith
  · exact Set.disjoint_left.mp (P.nonadj i j hj h1 h2) hxi hxj

theorem edgeSetP_sub_frontier {n : ℕ} [NeZero n] (hn : 3 ≤ n) (P : SimpleLoop n) (hinj : Function.Injective P.v) :
    edgeSetP P.v ⊆ frontier (loopRegion P) := by
  intro z hz
  have hzR := edgeSetP_sub_loopRegion hn P hinj hz
  refine ⟨subset_closure hzR, fun hint => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint)
  have hne : P.v (i + 1) ≠ P.v i := fun h => Erdos634.Draft.LaczFormal.WN.fin_add_one_ne (by omega) i (hinj h)
  have hdpos : 0 < ‖P.v (i + 1) - P.v i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [segment_eq_image'] at hi
  obtain ⟨s0, ⟨hs00, hs01⟩, rfl⟩ := hi
  set d := P.v (i + 1) - P.v i with hd
  set η : ℝ := min 1 (ε / (‖d‖ + 1)) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η ≤ ε / (‖d‖ + 1) := min_le_right _ _
  set s : ℝ := (1 - η) * s0 + η / 2 with hsdef
  have hs : 0 < s := by nlinarith
  have hs1 : s < 1 := by nlinarith
  have hxint := hball (show P.v i + s • d ∈ Metric.ball (P.v i + s0 • d) ε from by
    rw [Metric.mem_ball, dist_eq_norm]
    have e : P.v i + s • d - (P.v i + s0 • d) = (s - s0) • d := by rw [sub_smul]; abel
    rw [e, norm_smul, Real.norm_eq_abs]
    have habs : |s - s0| ≤ η / 2 := by
      rw [abs_le]; constructor <;> nlinarith
    have h3 : η * (‖d‖ + 1) ≤ ε := by
      have := mul_le_mul_of_nonneg_right hη2 (show (0 : ℝ) ≤ ‖d‖ + 1 by positivity)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    calc |s - s0| * ‖d‖ ≤ η / 2 * ‖d‖ := mul_le_mul_of_nonneg_right habs (norm_nonneg _)
      _ < ε := by nlinarith [norm_nonneg d])
  exact openEdge_not_interior hn P hinj i hs hs1 (fun j hj => openEdge_other P i hne hs hs1 j hj) hxint

theorem frontier_loopRegion_eq {n : ℕ} [NeZero n] (hn : 3 ≤ n) (P : SimpleLoop n) (hinj : Function.Injective P.v) :
    frontier (loopRegion P) = edgeSetP P.v :=
  Set.Subset.antisymm (frontier_loopRegion_sub_edge P) (edgeSetP_sub_frontier hn P hinj)

end Erdos634.Laczkovich.L1990NC3

#print axioms Erdos634.Laczkovich.L1990NC3.frontier_loopRegion_eq
