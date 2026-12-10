import Mathlib
import Erdos634.LineParam
import Erdos634.Draft.Wk23Lemma3NCWit
import Erdos634.Draft.Wk23ConvexAngleBridge

/-!
# Convex-angle bridge: from `EdgeData` at a vertex, and witnesses (both cases) on the dart

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 3), Beeson-Zhang.

(1) `hfr_of_edgeData`: the local-frontier hypothesis `hfr` of `Wk23ConvexAngleBridge.convex_angle_bridge` follows from `EdgeData Z P Q` at a vertex `V`
at which exactly two edges meet (`i1`: `P i1 = V`, `i2`: `Q i2 = V`, and `V` lies on no other edge): for small `ε`, `frontier Z ∩ ball V ε = (Ray V (Q i1 - V) ∪ Ray V (P i2 - V)) ∩ ball V ε`.
The remaining input for a `SimpleLoop` is the side condition "`V` lies on no other edge" (injectivity/`nonadj`/`adj` of the loop); it is a hypothesis here, not derived.
(2) The hypotheses of the bridge are satisfied non-vacuously, in BOTH cases, by the dart `Zd` of `Wk23Lemma3NCWit`:
`dart_reflex_instance` at the reflex vertex `R = (2,1)` (`Zd` is locally the reflex sector, (CV) fails), `dart_peak_instance` at the convex vertex `B = (1,3)` (`Zd` is locally the wedge, (CV) holds).
-/

namespace Erdos634.Draft.Wk23ConvexAngleBridgeWit

open Erdos634.Geometry Erdos634.CertCoord
open Erdos634.Laczkovich.L1990Loc
open Erdos634.Laczkovich.L1990NC2 (seg_coords)
open Erdos634.Draft.Wk23ConvexAngleBridge
open Erdos634.Draft.Wk23Lemma3NCWit

theorem hfr_of_edgeData {Z : Set Plane} {ι : Type} [Finite ι] {P Q : ι → Plane} (ed : EdgeData Z P Q) {i1 i2 : ι}
    {V : Plane} (h1 : P i1 = V) (h2 : Q i2 = V) (hother : ∀ k, k ≠ i1 → k ≠ i2 → V ∉ segment ℝ (P k) (Q k)) :
    ∃ ε : ℝ, 0 < ε ∧ frontier Z ∩ Metric.ball V ε = (Ray V (Q i1 - V) ∪ Ray V (P i2 - V)) ∩ Metric.ball V ε := by
  have hK : IsClosed (⋃ k : {k : ι // k ≠ i1 ∧ k ≠ i2}, segment ℝ (P k.1) (Q k.1)) :=
    isClosed_iUnion_of_finite (fun k => (Erdos634.LineParam.isCompact_segment _ _).isClosed)
  have hVK : V ∉ (⋃ k : {k : ι // k ≠ i1 ∧ k ≠ i2}, segment ℝ (P k.1) (Q k.1)) := by
    intro h
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 h
    exact hother k.1 k.2.1 k.2.2 hk
  obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 hK.isOpen_compl V hVK
  have hu : Q i1 - V ≠ 0 := by
    intro h
    apply ed.nd i1
    rw [h1]; exact (sub_eq_zero.1 h).symm
  have hw : P i2 - V ≠ 0 := by
    intro h
    apply ed.nd i2
    rw [h2]; exact sub_eq_zero.1 h
  have hnu : 0 < ‖Q i1 - V‖ := norm_pos_iff.2 hu
  have hnw : 0 < ‖P i2 - V‖ := norm_pos_iff.2 hw
  refine ⟨min r (min ‖Q i1 - V‖ ‖P i2 - V‖), lt_min hr (lt_min hnu hnw), ?_⟩
  set ε := min r (min ‖Q i1 - V‖ ‖P i2 - V‖) with hε
  have hεr : ε ≤ r := min_le_left _ _
  have hεu : ε ≤ ‖Q i1 - V‖ := (min_le_right _ _).trans (min_le_left _ _)
  have hεw : ε ≤ ‖P i2 - V‖ := (min_le_right _ _).trans (min_le_right _ _)
  ext q
  constructor
  · rintro ⟨hqf, hqb⟩
    refine ⟨?_, hqb⟩
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (ed.front hqf)
    by_cases hk1 : k = i1
    · subst hk1
      obtain ⟨t, ht0, ht1, e0, e1⟩ := seg_coords hk
      left
      refine ⟨t, ht0, plane_ext ?_ ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
        rw [e0, h1]
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
        rw [e1, h1]
    · by_cases hk2 : k = i2
      · subst hk2
        obtain ⟨t, ht0, ht1, e0, e1⟩ := seg_coords hk
        right
        refine ⟨1 - t, by linarith, plane_ext ?_ ?_⟩
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
          rw [e0, h2]; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
          rw [e1, h2]; ring
      · exfalso
        have hqK : q ∈ (⋃ k : {k : ι // k ≠ i1 ∧ k ≠ i2}, segment ℝ (P k.1) (Q k.1)) :=
          Set.mem_iUnion.2 ⟨⟨k, hk1, hk2⟩, hk⟩
        exact hrb (Metric.ball_subset_ball hεr hqb) hqK
  · rintro ⟨hqR, hqb⟩
    refine ⟨?_, hqb⟩
    have hd : ‖q - V‖ < ε := by
      have := Metric.mem_ball.1 hqb
      rwa [dist_eq_norm] at this
    rcases hqR with ⟨t, ht0, rfl⟩ | ⟨t, ht0, rfl⟩
    · have hn : ‖V + t • (Q i1 - V) - V‖ = t * ‖Q i1 - V‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]
      rw [hn] at hd
      have ht1 : t ≤ 1 := by
        by_contra hlt
        push_neg at hlt
        nlinarith
      apply ed.seg_front i1
      refine mem_segment_of_param (s := t) ?_ ?_ ht0 ht1
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]; rw [h1]
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]; rw [h1]
    · have hn : ‖V + t • (P i2 - V) - V‖ = t * ‖P i2 - V‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]
      rw [hn] at hd
      have ht1 : t ≤ 1 := by
        by_contra hlt
        push_neg at hlt
        nlinarith
      apply ed.seg_front i2
      refine mem_segment_of_param (s := 1 - t) ?_ ?_ (by linarith) (by linarith)
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]; rw [h2]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]; rw [h2]; ring

/-- regularity at `V`: interior points along a direction. -/
theorem mem_closure_of_dir {Z : Set Plane} {V : Plane} (s : Plane) {a : ℝ} (ha : 0 < a)
    (h : ∀ t : ℝ, 0 < t → t < a → V + t • s ∈ interior Z) : V ∈ closure (interior Z) := by
  rw [mem_closure_iff]
  intro o ho hVo
  obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 ho V hVo
  obtain ⟨δ, hδ, hb⟩ := small_step V s hr
  have ht0 : 0 < min (δ / 2) (a / 2) := lt_min (by linarith) (by linarith)
  have hta : min (δ / 2) (a / 2) < a := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have htδ : |min (δ / 2) (a / 2)| < δ := by
    rw [abs_of_pos ht0]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  exact ⟨V + min (δ / 2) (a / 2) • s, hrb (hb _ htδ), h _ ht0 hta⟩

/-- **Reflex instance.** At `R = (2,1)` of the dart (edges `C → R` and `R → A`): all hypotheses of the bridge hold, and `Zd` is locally the reflex sector;
(CV) fails. -/
theorem dart_reflex_instance :
    ∃ ε : ℝ, 0 < ε ∧ Zd ∩ Metric.ball (Pd 3) ε = Rcl (Pd 3) (Qd 3 - Pd 3) (Pd 2 - Pd 3) ∩ Metric.ball (Pd 3) ε ∧
      ¬ ∃ ε' : ℝ, 0 < ε' ∧ Convex ℝ (Zd ∩ Metric.ball (Pd 3) ε') := by
  have hc : crs (Qd 3 - Pd 3) (Pd 2 - Pd 3) ≠ 0 := by
    simp [crs, Pd, Qd, mkPt_zero, mkPt_one] <;> norm_num
  obtain ⟨ε, hε, hfr⟩ := hfr_of_edgeData edgeData_Zd (i1 := 3) (i2 := 2) (V := Pd 3) rfl (by simp [Pd, Qd])
    (by
      intro k hk1 hk2 hseg
      obtain ⟨s, hs0, hs1, e0, e1⟩ := seg_coords hseg
      fin_cases k <;> simp [Pd, Qd, mkPt_zero, mkPt_one] at e0 e1 hk1 hk2 <;> linarith)
  have hreg : Pd 3 ∈ closure (interior Zd) := by
    refine mem_closure_of_dir (mkPt 0 1) (a := 1 / 2) (by norm_num) ?_
    intro t ht0 ht1
    refine interior_of_open isOpen_OW OW_sub ?_
    simp only [Pd, OW, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one]
    simp [Matrix.cons_val_zero, mkPt_zero, mkPt_one]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hnot : ¬ ∃ ε' : ℝ, 0 < ε' ∧ Convex ℝ (Zd ∩ Metric.ball (Pd 3) ε') := by
    rintro ⟨ε', hε', hcv⟩
    exact R_not_convex ε' hε' (by simpa [Pd] using hcv)
  obtain ⟨_, _, _, hiff⟩ := convex_angle_bridge isClosed_Zd hc hε hfr hreg
  exact ⟨ε, hε, hiff.1 hnot, hnot⟩

/-- **Convex instance.** At the peak `B = (1,3)` of the dart (edges `A → B` and `B → C`): all hypotheses of the bridge hold, `Zd` is locally the wedge, (CV) holds. -/
theorem dart_peak_instance :
    ∃ ε : ℝ, 0 < ε ∧ Zd ∩ Metric.ball (Pd 1) ε = Wc (Pd 1) (Qd 1 - Pd 1) (Pd 0 - Pd 1) ∩ Metric.ball (Pd 1) ε ∧
      ∃ ε' : ℝ, 0 < ε' ∧ Convex ℝ (Zd ∩ Metric.ball (Pd 1) ε') := by
  have hc : crs (Qd 1 - Pd 1) (Pd 0 - Pd 1) ≠ 0 := by
    simp [crs, Pd, Qd, mkPt_zero, mkPt_one]; norm_num
  obtain ⟨ε, hε, hfr⟩ := hfr_of_edgeData edgeData_Zd (i1 := 1) (i2 := 0) (V := Pd 1) rfl (by simp [Pd, Qd])
    (by
      intro k hk1 hk2 hseg
      obtain ⟨s, hs0, hs1, e0, e1⟩ := seg_coords hseg
      fin_cases k <;> simp [Pd, Qd, mkPt_zero, mkPt_one] at e0 e1 hk1 hk2 <;> linarith)
  have hreg : Pd 1 ∈ closure (interior Zd) := by
    refine mem_closure_of_dir (mkPt 0 (-1)) (a := 1) (by norm_num) ?_
    intro t ht0 ht1
    refine interior_of_open isOpen_OW OW_sub ?_
    simp only [Pd, OW, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one]
    simp [Matrix.cons_val_zero, mkPt_zero, mkPt_one]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨_, _, hiff, _⟩ := convex_angle_bridge isClosed_Zd hc hε hfr hreg
  have hW : Zd ∩ Metric.ball (Pd 1) ε = Wc (Pd 1) (Qd 1 - Pd 1) (Pd 0 - Pd 1) ∩ Metric.ball (Pd 1) ε := by
    rcases (convex_angle_bridge isClosed_Zd hc hε hfr hreg).2.1 with h | h
    · exact h
    · exfalso
      -- the reflex case is impossible: (CV) holds at the peak (vertOK_peak)
      obtain ⟨⟨ε', hε', hcv⟩, _⟩ := vertOK_peak (by simp)
      exact Rcl_not_convex hc hε hε' h (by simpa [Pd] using hcv)
  exact ⟨ε, hε, hW, hiff.2 hW⟩

end Erdos634.Draft.Wk23ConvexAngleBridgeWit

#print axioms Erdos634.Draft.Wk23ConvexAngleBridgeWit.hfr_of_edgeData
#print axioms Erdos634.Draft.Wk23ConvexAngleBridgeWit.dart_reflex_instance
#print axioms Erdos634.Draft.Wk23ConvexAngleBridgeWit.dart_peak_instance
