import Mathlib
import Erdos634.Draft.Wk47D
import Erdos634.Draft.Wk48E
import Erdos634.Draft.Wk25CollarFinal
import Erdos634.Draft.ThmDHalfFan
import Erdos634.Draft.LaczFormalRGLoc

/-!
# Wk65A: the reflex sector of a simple loop (atom T3-0a): region near a reflex corner, and its area

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich (DCG 19 (1998), proof of Theorem 3: the
equations `p_i alpha + q_i beta + r_i gamma = delta_i` at a corner of A, also for a reflex corner), Beeson-Zhang (corpus `orientation_sign`, `leftCollar_of_area`).
* `wedge_of_ccw_reflex`: the reflex twin of `Wk23ConvexAngleBridge2.wedge_of_ccw_convex` (from the second half of `orientation_sign`): at a vertex with
  `oriP < 0` of a counterclockwise simple loop the region is locally `Rcl` (the complement of the open wedge).
* `vol_reflex_ball`: `|Rcl cap B(V, r)| + |Wc cap B(V, r)| = |B(V, r)|` (the two rays are null).
* `vol_Wc_small`: the area of the convex wedge (any orientation of the pair) near `V` is `cornerAngle a V b / 2 * r^2`.
* `dens_reflex`: the summed tile local angle of a dissection of the region at a reflex vertex is `2 pi - cornerAngle`.
-/

namespace Erdos634.Draft.Wk65

open scoped Classical Fin.NatCast
open MeasureTheory
open Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection Erdos634.Laczkovich.L1990Loc
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E
open Erdos634.Draft.Wk23ConvexAngleBridge Erdos634.Draft.Wk23ConvexAngleBridge2
open Erdos634.Draft.Wk25Shoe (shoe)

theorem wedge_of_ccw_reflex {N : ℕ} (R : RegionDissection N) {n : ℕ} [NeZero n] (hn : 3 ≤ n) (P : SimpleLoop n)
    (hinj : Function.Injective P.v) (hreg : R.region = loopRegion P)
    (hcorner : ∀ i : Fin n, oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0) (j : Fin n)
    (hcol : LeftCollar R.region (P.v j) (P.v (j + 1) - P.v j))
    (hneg : oriP (P.v (j - 1)) (P.v j) (P.v (j + 1)) < 0) :
    ∃ ε : ℝ, 0 < ε ∧ R.region ∩ Metric.ball (P.v j) ε =
      Rcl (P.v j) (P.v (j + 1) - P.v j) (P.v (j - 1) - P.v j) ∩ Metric.ball (P.v j) ε := by
  have ed := PolyHyp.toEdgeData (Erdos634.Laczkovich.L1990NC3.polyHyp_of_simpleLoop R hn P hinj hreg hcorner)
  obtain ⟨ε, hε, hfr⟩ := hfr_of_simpleLoop P hinj ed j
  have hZ : IsClosed R.region := (Erdos634.Laczkovich.L1990F6b.isCompact_region R).isClosed
  have hVfr : P.v j ∈ frontier R.region := ed.seg_front j (left_mem_segment ℝ _ _)
  have hreg' : P.v j ∈ closure (interior R.region) := region_regular R (hZ.frontier_subset hVfr)
  have hcrs : crs (P.v (j + 1) - P.v j) (P.v (j - 1) - P.v j) = oriP (P.v (j - 1)) (P.v j) (P.v (j + 1)) := crs_sw _ _ _
  have hc : crs (P.v (j + 1) - P.v j) (P.v (j - 1) - P.v j) ≠ 0 := by rw [hcrs]; exact hcorner j
  have key := (orientation_sign hZ hc hε hfr hreg' hcol).2
  exact ⟨ε, hε, key.1 (by rw [hcrs]; exact hneg)⟩

/-! ## the area of the reflex sector -/

theorem cA_swap (V u w q : Plane) : cA V u w q = cB V w u q := by
  unfold cA cB crs
  by_cases h : u 0 * w 1 - u 1 * w 0 = 0
  · have h' : w 0 * u 1 - w 1 * u 0 = 0 := by linarith
    rw [h, h']; simp
  · have h' : w 0 * u 1 - w 1 * u 0 ≠ 0 := by intro h2; apply h; linarith
    rw [div_eq_div_iff h h']
    ring

theorem cB_swap (V u w q : Plane) : cB V u w q = cA V w u q := by
  rw [cA_swap V w u q]

theorem Wc_swap (V u w : Plane) : Wc V u w = Wc V w u := by
  ext q
  simp only [Wc, Set.mem_setOf_eq]
  rw [cA_swap V u w q, cB_swap V u w q]
  exact and_comm

theorem cA_cont (V u w : Plane) : Continuous (cA V u w) := by
  unfold cA
  apply Continuous.div_const
  fun_prop

theorem cB_cont (V u w : Plane) : Continuous (cB V u w) := by
  unfold cB
  apply Continuous.div_const
  fun_prop

theorem Wo_measurable (V u w : Plane) : MeasurableSet (Wo V u w) := by
  have h1 : MeasurableSet {q : Plane | 0 < cA V u w q} :=
    (isOpen_lt continuous_const (cA_cont V u w)).measurableSet
  have h2 : MeasurableSet {q : Plane | 0 < cB V u w q} :=
    (isOpen_lt continuous_const (cB_cont V u w)).measurableSet
  exact h1.inter h2

theorem Rcl_eq_compl (V u w : Plane) : Rcl V u w = (Wo V u w)ᶜ := by
  ext q
  simp [Rcl, Wo]

theorem Rcl_measurable (V u w : Plane) : MeasurableSet (Rcl V u w) := by
  rw [Rcl_eq_compl]; exact (Wo_measurable V u w).compl

theorem Wc_measurable (V u w : Plane) : MeasurableSet (Wc V u w) := by
  have h1 : MeasurableSet {q : Plane | 0 ≤ cA V u w q} :=
    (isClosed_le continuous_const (cA_cont V u w)).measurableSet
  have h2 : MeasurableSet {q : Plane | 0 ≤ cB V u w q} :=
    (isClosed_le continuous_const (cB_cont V u w)).measurableSet
  exact h1.inter h2

theorem vol_line_cA (V u w : Plane) (hc : crs u w ≠ 0) (hw : w ≠ 0) :
    volume {q : Plane | cA V u w q = 0} = 0 := by
  have : {q : Plane | cA V u w q = 0} = {q : Plane | cross w (q - V) = 0} := by
    ext q
    simp only [Set.mem_setOf_eq, cA, cross, div_eq_zero_iff, hc, or_false]
    simp only [PiLp.sub_apply]
    constructor <;> intro h <;> linarith
  rw [this]
  exact Erdos634.Draft.ThmDHalf.volume_line_null V w hw

theorem vol_line_cB (V u w : Plane) (hc : crs u w ≠ 0) (hu : u ≠ 0) :
    volume {q : Plane | cB V u w q = 0} = 0 := by
  have : {q : Plane | cB V u w q = 0} = {q : Plane | cross u (q - V) = 0} := by
    ext q
    simp only [Set.mem_setOf_eq, cB, cross, div_eq_zero_iff, hc, or_false]
    simp only [PiLp.sub_apply]
  rw [this]
  exact Erdos634.Draft.ThmDHalf.volume_line_null V u hu

theorem ne_zero_left {u w : Plane} (hc : crs u w ≠ 0) : u ≠ 0 := by
  intro h; apply hc; rw [h]; unfold crs; simp

theorem ne_zero_right {u w : Plane} (hc : crs u w ≠ 0) : w ≠ 0 := by
  intro h; apply hc; rw [h]; unfold crs; simp

theorem vol_reflex_ball (V u w : Plane) (hc : crs u w ≠ 0) (r : ℝ) :
    volume (Rcl V u w ∩ Metric.ball V r) + volume (Wc V u w ∩ Metric.ball V r) = volume (Metric.ball V r) := by
  have hQ : MeasurableSet (Rcl V u w ∩ Metric.ball V r) := (Rcl_measurable V u w).inter measurableSet_ball
  have hunion : (Wc V u w ∩ Metric.ball V r) ∪ (Rcl V u w ∩ Metric.ball V r) = Metric.ball V r := by
    ext q
    simp only [Set.mem_union, Set.mem_inter_iff]
    constructor
    · rintro (h | h) <;> exact h.2
    · intro hq
      by_cases h : q ∈ Rcl V u w
      · exact Or.inr ⟨h, hq⟩
      · left
        refine ⟨?_, hq⟩
        rw [Rcl_eq_compl] at h
        have h' : q ∈ Wo V u w := by simpa using h
        exact ⟨h'.1.le, h'.2.le⟩
  have hnull : volume ((Wc V u w ∩ Metric.ball V r) ∩ (Rcl V u w ∩ Metric.ball V r)) = 0 := by
    refine measure_mono_null ?_ (measure_union_null (vol_line_cA V u w hc (ne_zero_right hc)) (vol_line_cB V u w hc (ne_zero_left hc)))
    rintro q ⟨⟨hW, -⟩, hR, -⟩
    rw [Rcl_eq_compl] at hR
    have hR' : ¬ (0 < cA V u w q ∧ 0 < cB V u w q) := by simpa [Wo] using hR
    obtain ⟨h1, h2⟩ := hW
    by_cases hA : cA V u w q = 0
    · exact Or.inl hA
    · right
      have hApos : 0 < cA V u w q := lt_of_le_of_ne h1 (Ne.symm hA)
      exact le_antisymm (not_lt.mp (fun h => hR' ⟨hApos, h⟩)) h2
  have := measure_union_add_inter (μ := volume) (Wc V u w ∩ Metric.ball V r) hQ
  rw [hunion, hnull, add_zero] at this
  rw [this, add_comm]

theorem vol_Wc_small {a V b : Plane} (hA : 0 < oriP a V b) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r ≤ ρ →
      volume (Wc V (b - V) (a - V) ∩ Metric.ball V r) = ENNReal.ofReal (cornerAngle a V b / 2 * r ^ 2) := by
  obtain ⟨rT, hrT, hT⟩ := (triOf a V b hA).volume_inter_ball_localAngle V
  obtain ⟨ρ1, hρ1, hcl⟩ := Erdos634.Draft.Wk47B.closedTri_local hA
  refine ⟨min rT ρ1, lt_min hrT hρ1, fun r hr hrle => ?_⟩
  have hset : Wc V (b - V) (a - V) ∩ Metric.ball V r = (triOf a V b hA).carrier ∩ Metric.ball V r := by
    ext y
    simp only [Set.mem_inter_iff, Metric.mem_ball]
    rw [carrier_triOf, Erdos634.Draft.Wk47B.mem_Wc_iff hA y]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(hcl y (lt_of_lt_of_le h2 (hrle.trans (min_le_right _ _)))).mpr h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(hcl y (lt_of_lt_of_le h2 (hrle.trans (min_le_right _ _)))).mp h1, h2⟩
  rw [hset, hT r hr (hrle.trans (min_le_left _ _)), Erdos634.Draft.Wk47D.localAngle_triOf hA]

theorem cornerAngle_comm (a V b : Plane) : cornerAngle a V b = cornerAngle b V a := by
  unfold cornerAngle
  exact EuclideanGeometry.angle_comm _ _ _

/-- the area of the closed wedge at `V` spanned by the rays to `a` and `b` (either orientation): `cornerAngle / 2 * r^2` -/
theorem vol_Wc_small' {a V b : Plane} (hA : oriP a V b ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r ≤ ρ →
      volume (Wc V (b - V) (a - V) ∩ Metric.ball V r) = ENNReal.ofReal (cornerAngle a V b / 2 * r ^ 2) := by
  rcases lt_or_gt_of_ne hA with h | h
  · have hb : 0 < oriP b V a := by
      have : oriP b V a = - oriP a V b := by unfold oriP; ring
      rw [this]; linarith
    obtain ⟨ρ, hρ, hv⟩ := vol_Wc_small hb
    refine ⟨ρ, hρ, fun r hr hrle => ?_⟩
    rw [Wc_swap, hv r hr hrle, cornerAngle_comm]
  · exact vol_Wc_small h

/-- the summed local angle of a dissection of the region at a reflex vertex -/
theorem dens_reflex {N : ℕ} [NeZero N] (R : RegionDissection N) {n : ℕ} [NeZero n] (hn : 3 ≤ n) (P : SimpleLoop n)
    (hs : 0 < shoe P.v) (hinj : Function.Injective P.v) (hreg : R.region = loopRegion P)
    (hcorner : ∀ i : Fin n, oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0) (j : Fin n)
    (hneg : oriP (P.v (j - 1)) (P.v j) (P.v (j + 1)) < 0) :
    ∑ i, (R.tile i).localAngle (P.v j) = 2 * Real.pi - cornerAngle (P.v (j - 1)) (P.v j) (P.v (j + 1)) := by
  have hpi := Real.pi_pos
  have hcol : LeftCollar R.region (P.v j) (P.v (j + 1) - P.v j) := by
    rw [hreg]
    exact Erdos634.Draft.Wk25CollarFinal.leftCollar_of_area hn P hinj hs j
  obtain ⟨ε, hε, hW⟩ := wedge_of_ccw_reflex R hn P hinj hreg hcorner j hcol hneg
  obtain ⟨ρ, hρ, hv⟩ := vol_Wc_small' (hcorner j)
  have hc : crs (P.v (j + 1) - P.v j) (P.v (j - 1) - P.v j) ≠ 0 := by
    rw [crs_sw]; exact hcorner j
  have hang : 0 ≤ cornerAngle (P.v (j - 1)) (P.v j) (P.v (j + 1)) := by
    unfold cornerAngle; exact EuclideanGeometry.angle_nonneg _ _ _
  have hlt : cornerAngle (P.v (j - 1)) (P.v j) (P.v (j + 1)) ≤ Real.pi := by
    unfold cornerAngle; exact EuclideanGeometry.angle_le_pi _ _ _
  refine Erdos634.Draft.LaczFormal.RG.sum_localAngle_of_vol R (Fin.pos (0 : Fin N)) (P.v j) _ (by linarith) (min ε ρ) (lt_min hε hρ) (fun r hr hrle => ?_)
  have hrε : r ≤ ε := hrle.trans (min_le_left _ _)
  have hrρ : r ≤ ρ := hrle.trans (min_le_right _ _)
  have hsub : R.region ∩ Metric.ball (P.v j) r = Rcl (P.v j) (P.v (j + 1) - P.v j) (P.v (j - 1) - P.v j) ∩ Metric.ball (P.v j) r := by
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      have : y ∈ R.region ∩ Metric.ball (P.v j) ε := ⟨h1, Metric.ball_subset_ball hrε h2⟩
      rw [hW] at this
      exact ⟨this.1, h2⟩
    · rintro ⟨h1, h2⟩
      have : y ∈ Rcl (P.v j) (P.v (j + 1) - P.v j) (P.v (j - 1) - P.v j) ∩ Metric.ball (P.v j) ε :=
        ⟨h1, Metric.ball_subset_ball hrε h2⟩
      rw [← hW] at this
      exact ⟨this.1, h2⟩
  rw [hsub]
  have h1 := vol_reflex_ball (P.v j) (P.v (j + 1) - P.v j) (P.v (j - 1) - P.v j) hc r
  have h2 := hv r hr hrρ
  rw [h2, volume_ball_plane _ hr.le] at h1
  have hfin : ENNReal.ofReal (cornerAngle (P.v (j - 1)) (P.v j) (P.v (j + 1)) / 2 * r ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hle : cornerAngle (P.v (j - 1)) (P.v j) (P.v (j + 1)) / 2 * r ^ 2 ≤ Real.pi * r ^ 2 := by
    have : 0 ≤ r ^ 2 := by positivity
    nlinarith
  have h3 : volume (Rcl (P.v j) (P.v (j + 1) - P.v j) (P.v (j - 1) - P.v j) ∩ Metric.ball (P.v j) r) =
      ENNReal.ofReal (Real.pi * r ^ 2) - ENNReal.ofReal (cornerAngle (P.v (j - 1)) (P.v j) (P.v (j + 1)) / 2 * r ^ 2) := by
    rw [← h1]
    exact (ENNReal.add_sub_cancel_right hfin).symm
  rw [h3, ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1
  ring

end Erdos634.Draft.Wk65

#print axioms Erdos634.Draft.Wk65.wedge_of_ccw_reflex
#print axioms Erdos634.Draft.Wk65.vol_reflex_ball
#print axioms Erdos634.Draft.Wk65.vol_Wc_small'
#print axioms Erdos634.Draft.Wk65.dens_reflex
