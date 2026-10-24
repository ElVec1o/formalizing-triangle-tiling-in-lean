import Mathlib
import Erdos634.Draft.LaczFormal1990H
import Erdos634.EdgeDisjoint
import Erdos634.EdgeChain

/-!
# Laczkovich (Combinatorica 10 (1990), Thm 1/2; DCG 48 (2012), Lemma 3.9): direction group, part I (B2)

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990); DCG 48 (2012)), Beeson-Zhang.

Local geometry.
* `exists_side_parallel`: a segment `[x,y]` (x != y) all of whose points lie on the boundary of tiles of a finite
  family is parallel to a side of one of them (pigeonhole on 3 sides per tile).
* `contact_parallel`: two tiles with disjoint interiors that share a positive-length segment have a side each
  parallel to it (so, adjacent tiles share a direction).
* `local_contact`: two tiles with disjoint interiors that share a point which is a vertex of neither share a
  positive-length segment (the two half-discs at the point lie on opposite sides of one line).
-/

namespace Erdos634.Laczkovich.L1990I

open Erdos634.Geometry Erdos634.Laczkovich.L1990G Erdos634.Laczkovich.L1990H Erdos634.EdgeDisjoint

theorem exists_coord_zero_of_frontier (T : Tri) {p : Plane} (hp : p ∈ T.carrier)
    (hpi : p ∉ interior T.carrier) : ∃ k, T.basis.coord k p = 0 := by
  by_contra hne
  push_neg at hne
  have hge : ∀ i, 0 ≤ T.basis.coord i p := by
    rw [T.carrier_eq_nonneg_coord] at hp; exact hp
  have hpos : ∀ i, 0 < T.basis.coord i p := fun i => lt_of_le_of_ne (hge i) (hne i).symm
  obtain ⟨r, hr, hsub⟩ := T.ball_subset_of_pos hpos
  exact hpi (mem_interior.mpr ⟨Metric.ball p r, hsub, Metric.isOpen_ball, Metric.mem_ball_self hr⟩)

theorem side_kernel (T : Tri) (k : Fin 3) : (T.basis.coord k).linear (side T (k + 1)) = 0 := by
  have h1 : ∀ j : Fin 3, k + 1 + 1 ≠ k ∧ k + 1 ≠ k := by
    intro _; revert k; decide
  have hk : k + 1 + 1 ≠ k := by revert k; decide
  have hk' : k + 1 ≠ k := by revert k; decide
  have := (T.basis.coord k).linearMap_vsub (T.pts (k + 1 + 1)) (T.pts (k + 1))
  rw [vsub_eq_sub, vsub_eq_sub] at this
  unfold side
  rw [this]
  have e1 : T.basis.coord k (T.pts (k + 1 + 1)) = 0 := T.basis.coord_apply_ne hk.symm
  have e2 : T.basis.coord k (T.pts (k + 1)) = 0 := T.basis.coord_apply_ne hk'.symm
  rw [e1, e2]; simp

theorem exists_side_parallel {ι : Type*} [Finite ι] (T : ι → Tri) {x y : Plane}
    (hcov : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ i, (x + t • (y - x)) ∈ (T i).carrier ∧
      (x + t • (y - x)) ∉ interior (T i).carrier) :
    ∃ i k, cross (y - x) (side (T i) k) = 0 := by
  classical
  have h2 : ∀ t : Set.Icc (0:ℝ) 1, ∃ q : ι × Fin 3,
      (T q.1).basis.coord q.2 (x + (t : ℝ) • (y - x)) = 0 := by
    intro t
    obtain ⟨i, h1, h2⟩ := hcov t t.2
    obtain ⟨k, hk⟩ := exists_coord_zero_of_frontier (T i) h1 h2
    exact ⟨(i, k), hk⟩
  choose F hF using h2
  haveI : Infinite (Set.Icc (0:ℝ) 1) := (Set.Icc_infinite (by norm_num : (0:ℝ) < 1)).to_subtype
  obtain ⟨s, t, hst, hFst⟩ := Finite.exists_ne_map_eq_of_infinite F
  have hs := hF s
  have ht := hF t
  rw [← hFst] at ht
  set q := F s with hq
  set f := (T q.1).basis.coord q.2 with hf
  have hdiff : f.linear (((s : ℝ) - t) • (y - x)) = 0 := by
    have := f.linearMap_vsub (x + (s : ℝ) • (y - x)) (x + (t : ℝ) • (y - x))
    rw [vsub_eq_sub, vsub_eq_sub] at this
    have e : x + (s : ℝ) • (y - x) - (x + (t : ℝ) • (y - x)) = ((s : ℝ) - t) • (y - x) := by
      rw [sub_smul]; abel
    rw [e] at this
    rw [this, hs, ht]; simp
  have hne : (s : ℝ) - t ≠ 0 := by
    intro h
    exact hst (Subtype.ext (by linarith))
  have hyx : f.linear (y - x) = 0 := by
    rw [map_smul] at hdiff
    simpa [hne] using hdiff
  have hside : f.linear (side (T q.1) (q.2 + 1)) = 0 := side_kernel (T q.1) q.2
  have hnz : f.linear ≠ 0 := (T q.1).coord_linear_ne_zero q.2
  have hn := rotVec_ne_zero hnz
  have c1 : cross (rotVec f.linear) (y - x) = 0 := by rw [← rotVec_spec]; exact hyx
  have c2 : cross (rotVec f.linear) (side (T q.1) (q.2 + 1)) = 0 := by
    rw [← rotVec_spec]; exact hside
  exact ⟨q.1, q.2 + 1, cross_eq_zero_of_common_ker hn c1 c2⟩

theorem not_mem_interior_of_disjoint {S T : Tri}
    (hd : Disjoint (interior S.carrier) (interior T.carrier)) {z : Plane} (hz : z ∈ T.carrier) :
    z ∉ interior S.carrier := by
  intro hzS
  have hcl : z ∈ closure (interior T.carrier) := by
    rw [T.convex.closure_interior_eq_closure_of_nonempty_interior T.interior_nonempty]
    exact subset_closure hz
  obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.mp hcl _ isOpen_interior hzS
  exact Set.disjoint_left.mp hd hw1 hw2

theorem point_mem_segment (x y : Plane) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    x + t • (y - x) ∈ segment ℝ x y := by
  rw [segment_eq_image']
  exact ⟨t, ht, rfl⟩

/-- Tiles with disjoint interiors that share a positive-length segment have sides parallel to it. -/
theorem contact_parallel {S T : Tri}
    (hd : Disjoint (interior S.carrier) (interior T.carrier)) {x y : Plane}
    (hseg : segment ℝ x y ⊆ S.carrier ∩ T.carrier) :
    (∃ k, cross (y - x) (side S k) = 0) ∧ (∃ k, cross (y - x) (side T k) = 0) := by
  constructor
  · obtain ⟨_, k, hk⟩ := exists_side_parallel (ι := Unit) (fun _ => S) (x := x) (y := y) (by
      intro t ht
      have hm := hseg (point_mem_segment x y ht)
      exact ⟨(), hm.1, not_mem_interior_of_disjoint hd hm.2⟩)
    exact ⟨k, hk⟩
  · obtain ⟨_, k, hk⟩ := exists_side_parallel (ι := Unit) (fun _ => T) (x := x) (y := y) (by
      intro t ht
      have hm := hseg (point_mem_segment x y ht)
      exact ⟨(), hm.2, not_mem_interior_of_disjoint hd.symm hm.1⟩)
    exact ⟨k, hk⟩

/-! ## Wedge: two edge-interior points with a common inward direction -/

theorem interiors_meet_of_dir (S T : Tri) (k l : Fin 3) (p : Plane)
    (hpS : p ∈ S.carrier) (hpT : p ∈ T.carrier)
    (hS1 : 0 < S.basis.coord (k + 1) p) (hS2 : 0 < S.basis.coord (k + 2) p)
    (hT1 : 0 < T.basis.coord (l + 1) p) (hT2 : 0 < T.basis.coord (l + 2) p)
    (v : Plane) (hvS : 0 < (S.basis.coord k).linear v) (hvT : 0 < (T.basis.coord l).linear v) :
    (interior S.carrier ∩ interior T.carrier).Nonempty := by
  classical
  have hfin : ∀ j i : Fin 3, i = j ∨ i = j + 1 ∨ i = j + 2 := by decide
  set W : Set Plane := {y | 0 < S.basis.coord (k + 1) y ∧ 0 < S.basis.coord (k + 2) y ∧
      0 < T.basis.coord (l + 1) y ∧ 0 < T.basis.coord (l + 2) y} with hW
  have hWopen : IsOpen W := by
    have c : ∀ (U : Tri) (j : Fin 3), Continuous (U.basis.coord j) := fun U j =>
      AffineMap.continuous_of_finiteDimensional _
    exact ((isOpen_lt continuous_const (c S (k+1))).inter
      ((isOpen_lt continuous_const (c S (k+2))).inter
        ((isOpen_lt continuous_const (c T (l+1))).inter
          (isOpen_lt continuous_const (c T (l+2))))))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hWopen p ⟨hS1, hS2, hT1, hT2⟩
  have hvne : v ≠ 0 := by rintro rfl; simp at hvS
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  set t : ℝ := r / (2 * ‖v‖) with ht
  have htpos : 0 < t := by positivity
  set y : Plane := p + t • v with hy
  have hdist : dist y p < r := by
    have : dist y p = t * ‖v‖ := by
      simp [hy, dist_eq_norm, norm_smul, abs_of_pos htpos]
    rw [this, ht]
    have : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp
    rw [this]; linarith
  have hyW : y ∈ W := hball (Metric.mem_ball.mpr hdist)
  have hS0 : 0 ≤ S.basis.coord k p := by
    have := (S.carrier_eq_nonneg_coord ▸ hpS : p ∈ {y | ∀ i, 0 ≤ S.basis.coord i y}); exact this k
  have hT0 : 0 ≤ T.basis.coord l p := by
    have := (T.carrier_eq_nonneg_coord ▸ hpT : p ∈ {y | ∀ i, 0 ≤ T.basis.coord i y}); exact this l
  have hSk : 0 < S.basis.coord k y := by
    have := coord_add_smul (S.basis.coord k) p v t
    rw [hy, this]; nlinarith
  have hTl : 0 < T.basis.coord l y := by
    have := coord_add_smul (T.basis.coord l) p v t
    rw [hy, this]; nlinarith
  have hSall : ∀ i, 0 < S.basis.coord i y := by
    intro i
    rcases hfin k i with rfl | rfl | rfl
    · exact hSk
    · exact hyW.1
    · exact hyW.2.1
  have hTall : ∀ i, 0 < T.basis.coord i y := by
    intro i
    rcases hfin l i with rfl | rfl | rfl
    · exact hTl
    · exact hyW.2.2.1
    · exact hyW.2.2.2
  obtain ⟨rS, hrS, hsubS⟩ := S.ball_subset_of_pos hSall
  obtain ⟨rT, hrT, hsubT⟩ := T.ball_subset_of_pos hTall
  refine ⟨y, ?_, ?_⟩
  · exact mem_interior.mpr ⟨Metric.ball y rS, hsubS, Metric.isOpen_ball, Metric.mem_ball_self hrS⟩
  · exact mem_interior.mpr ⟨Metric.ball y rT, hsubT, Metric.isOpen_ball, Metric.mem_ball_self hrT⟩

end Erdos634.Laczkovich.L1990I
