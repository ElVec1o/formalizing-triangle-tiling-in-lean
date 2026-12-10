import Mathlib
import Erdos634.Draft.Wk23ConvexAngleBridgeWit
import Erdos634.Draft.L1990NC3J

/-!
# Laczkovich 1990 Lemma 3, printed non-convex form: closing the three open items of `Wk23ConvexAngleBridge`

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 3), Beeson-Zhang.

(1) `v_not_on_other_edge`: for a `SimpleLoop` with injective vertices, `v j` lies on no edge `[v k, v (k+1)]` with `k ∉ {j, j-1}`
    (from `nonadj`, `adj`, injectivity).  Hence `hfr` at every vertex of a simple loop (`hfr_of_simpleLoop`).
(2) `region_regular`: every point of the region of a `RegionDissection` (union of nondegenerate tiles) lies in `closure (interior region)`.
(3) `orientation_sign`: if the interior of `Z` is on the LEFT of the outgoing edge at `V` (the collar `V + t u + s rot u`, `0 < t < a`, `0 < s < b`, lies in `Z`;
    this is the definition of "counter-clockwise" used here), then `0 < crs u w` iff `Z` is locally the wedge (interior angle `θ < π`),
    and `crs u w < 0` iff `Z` is locally the reflex sector (interior angle `2π − θ > π`); `crs (v(j+1)-v j) (v(j-1)-v j) = oriP (v(j-1)) (v j) (v(j+1))`.
NAMED BLOCKER (not closed): deriving the left-collar hypothesis from the signed-area field `0 < ∑ cross` of `SimplePoly.ccw` (needs "winding number `+1` inside for a
positively oriented simple loop", i.e. a Jordan-type fact not in the corpus).  The collar hypothesis is therefore an explicit hypothesis, not weakened.
Angle-form Lemma 3: `lemma3_nc_print_angle` (hypothesis at each vertex on the line: the local sector is the closed wedge, i.e. interior angle `< π`, plus the printed clause (VS));
`lemma3_nc_print_ccw` (hypotheses: ccw collar and `0 < oriP`).
-/

namespace Erdos634.Draft.Wk23ConvexAngleBridge2

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection Erdos634.Laczkovich.L1990Loc
open Erdos634.Draft.Wk23ConvexAngleBridge Erdos634.Draft.Wk23ConvexAngleBridgeWit Erdos634.Draft.LaczFormal4E
open Erdos634.Laczkovich.L1990A (Balance)
open Erdos634.Laczkovich.L1990F5 (SlopeIn)
open Erdos634.Laczkovich.L1990F3 (absc)

/-! ## (1) no other edge through a vertex -/

theorem v_not_on_other_edge {n : ℕ} [NeZero n] (P : SimpleLoop n) (hinj : Function.Injective P.v) (j k : Fin n)
    (hk1 : k ≠ j) (hk2 : k ≠ j - 1) : P.v j ∉ segment ℝ (P.v k) (P.v (k + 1)) := by
  intro hm
  by_cases hk : k = j + 1
  · subst hk
    have h := P.adj j
    have hm' : P.v j ∈ segment ℝ (P.v j) (P.v (j + 1)) ∩ segment ℝ (P.v (j + 1)) (P.v (j + 2)) :=
      ⟨left_mem_segment ℝ _ _, by rwa [add_assoc, one_add_one_eq_two] at hm⟩
    rw [h] at hm'
    have := Set.mem_singleton_iff.1 hm'
    exact Erdos634.Draft.LaczFormal.WN.fin_add_one_ne (by have := P.three_le; omega) j (hinj this).symm
  · have hd := P.nonadj j k hk1 hk (by intro h; exact hk2 (eq_sub_of_add_eq h))
    exact Set.disjoint_left.1 hd (left_mem_segment ℝ _ _) hm

/-- the local frontier hypothesis `hfr` at every vertex `v j` of an `EdgeData` simple loop. -/
theorem hfr_of_simpleLoop {n : ℕ} [NeZero n] {Z : Set Plane} (P : SimpleLoop n) (hinj : Function.Injective P.v)
    (ed : EdgeData Z (fun i : Fin n => P.v i) (fun i : Fin n => P.v (i + 1))) (j : Fin n) :
    ∃ ε : ℝ, 0 < ε ∧ frontier Z ∩ Metric.ball (P.v j) ε =
      (Ray (P.v j) (P.v (j + 1) - P.v j) ∪ Ray (P.v j) (P.v (j - 1) - P.v j)) ∩ Metric.ball (P.v j) ε := by
  obtain ⟨ε, hε, h⟩ := hfr_of_edgeData ed (i1 := j) (i2 := j - 1) (V := P.v j) rfl
    (by show P.v (j - 1 + 1) = P.v j; rw [sub_add_cancel])
    (fun k hk1 hk2 => v_not_on_other_edge P hinj j k hk1 hk2)
  exact ⟨ε, hε, h⟩

/-! ## (2) regularity -/

theorem region_regular {N : ℕ} (R : RegionDissection N) {V : Plane} (hV : V ∈ R.region) : V ∈ closure (interior R.region) := by
  rw [← R.covers] at hV
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hV
  have h1 : closure (interior (R.tile i).carrier) = closure (R.tile i).carrier :=
    (R.tile i).convex.closure_interior_eq_closure_of_nonempty_interior (R.tile i).interior_nonempty
  have h2 : closure (R.tile i).carrier = (R.tile i).carrier := (R.tile i).isCompact.isClosed.closure_eq
  have : V ∈ closure (interior (R.tile i).carrier) := by rw [h1, h2]; exact hi
  exact closure_mono (R.tile_interior_subset i) this

/-! ## (3) orientation -/

/-- left normal. -/
noncomputable def rot (u : Plane) : Plane := mkPt (-(u 1)) (u 0)

theorem crs_sw (a V x : Plane) : crs (x - V) (a - V) = Erdos634.Draft.LaczFormal4E.oriP a V x := by
  simp only [crs, Erdos634.Draft.LaczFormal4E.oriP, PiLp.sub_apply]
  ring

theorem collar_cB (V u w : Plane) (t s : ℝ) :
    cB V u w (V + t • u + s • rot u) = s * (u 0 ^ 2 + u 1 ^ 2) / crs u w := by
  simp only [cB, rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one]
  congr 1
  ring

theorem collar_cA (V u w : Plane) (t s : ℝ) :
    cA V u w (V + t • u + s • rot u) = (t * crs u w - s * (u 0 * w 0 + u 1 * w 1)) / crs u w := by
  simp only [cA, crs, rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one]
  congr 1
  ring

theorem norm_sq_pos {u w : Plane} (hc : crs u w ≠ 0) : 0 < u 0 ^ 2 + u 1 ^ 2 := by
  by_contra h
  have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  apply hc
  unfold crs
  rw [h0, h1]; ring

/-- the interior is on the LEFT of the directed edge from `V` in direction `u`: for every small distance `t` along the edge, the points a small
distance `s` to the left of `V + t u` lie in `Z`.  (The admissible `s` may shrink with `t`, as for a wedge.) -/
def LeftCollar (Z : Set Plane) (V u : Plane) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, 0 < t → t < a → ∃ b : ℝ, 0 < b ∧ ∀ s : ℝ, 0 < s → s < b → V + t • u + s • rot u ∈ Z

theorem collar_point {Z : Set Plane} {V u w : Plane} (hc : crs u w ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hcol0 : LeftCollar Z V u) :
    ∃ q ∈ Z ∩ Metric.ball V ε, 0 < cA V u w q ∧
      ((0 < crs u w → 0 < cB V u w q) ∧ (crs u w < 0 → cB V u w q < 0)) := by
  obtain ⟨a, ha, hcol⟩ := hcol0
  obtain ⟨δ, hδ, hδb⟩ := small_step V u hε
  set t0 : ℝ := min (a / 2) (δ / 2) with ht0
  have ht0p : 0 < t0 := lt_min (by linarith) (by linarith)
  have ht0a : t0 < a := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨b, hb, hcolb⟩ := hcol t0 ht0p ht0a
  have ht0δ : |t0| < δ := by
    rw [abs_of_pos ht0p]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hcont : Continuous fun s : ℝ => V + t0 • u + s • rot u := by fun_prop
  have hp0 : V + t0 • u + (0 : ℝ) • rot u = V + t0 • u := by simp
  -- ball
  have hopen1 : IsOpen ((fun s : ℝ => V + t0 • u + s • rot u) ⁻¹' Metric.ball V ε) := Metric.isOpen_ball.preimage hcont
  have h01 : (0 : ℝ) ∈ (fun s : ℝ => V + t0 • u + s • rot u) ⁻¹' Metric.ball V ε := by
    simp only [Set.mem_preimage]; rw [hp0]; exact hδb t0 ht0δ
  obtain ⟨δ1, hδ1, hb1⟩ := Metric.isOpen_iff.1 hopen1 0 h01
  -- cA > 0
  have hcontA : Continuous fun s : ℝ => cA V u w (V + t0 • u + s • rot u) := by
    unfold cA; fun_prop
  have hopen2 : IsOpen ((fun s : ℝ => cA V u w (V + t0 • u + s • rot u)) ⁻¹' Set.Ioi 0) := isOpen_Ioi.preimage hcontA
  have h02 : (0 : ℝ) ∈ (fun s : ℝ => cA V u w (V + t0 • u + s • rot u)) ⁻¹' Set.Ioi 0 := by
    simp only [Set.mem_preimage, Set.mem_Ioi]; rw [hp0, cA_Vu hc]; exact ht0p
  obtain ⟨δ2, hδ2, hb2⟩ := Metric.isOpen_iff.1 hopen2 0 h02
  set s0 : ℝ := min (min δ1 δ2) b / 2 with hs0
  have hs0p : 0 < s0 := by have := lt_min (lt_min hδ1 hδ2) hb; linarith
  have hs0m : |s0| < min δ1 δ2 := by
    rw [abs_of_pos hs0p]; have := min_le_left (min δ1 δ2) b; have := lt_min (lt_min hδ1 hδ2) hb; linarith
  have hs0b : s0 < b := by
    have := min_le_right (min δ1 δ2) b; have := lt_min (lt_min hδ1 hδ2) hb; linarith
  have hm1 : s0 ∈ Metric.ball (0 : ℝ) δ1 := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact lt_of_lt_of_le hs0m (min_le_left _ _)
  have hm2 : s0 ∈ Metric.ball (0 : ℝ) δ2 := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact lt_of_lt_of_le hs0m (min_le_right _ _)
  have hnp := norm_sq_pos hc
  refine ⟨V + t0 • u + s0 • rot u, ⟨hcolb s0 hs0p hs0b, hb1 hm1⟩, hb2 hm2, ?_, ?_⟩
  · intro h
    rw [collar_cB]; exact div_pos (mul_pos hs0p hnp) h
  · intro h
    rw [collar_cB]; exact div_neg_of_pos_of_neg (mul_pos hs0p hnp) h

/-- **Orientation statement.**  With the interior on the left of the outgoing edge `u` at `V` (collar hypothesis), the interior angle is below `π`
(`Z` locally the wedge) iff `0 < crs u w`, and is reflex iff `crs u w < 0`. -/
theorem orientation_sign {Z : Set Plane} (hZ : IsClosed Z) {V u w : Plane} (hc : crs u w ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hfr : frontier Z ∩ Metric.ball V ε = (Ray V u ∪ Ray V w) ∩ Metric.ball V ε) (hreg : V ∈ closure (interior Z))
    (hcol : LeftCollar Z V u) :
    (0 < crs u w ↔ Z ∩ Metric.ball V ε = Wc V u w ∩ Metric.ball V ε) ∧
    (crs u w < 0 ↔ Z ∩ Metric.ball V ε = Rcl V u w ∩ Metric.ball V ε) := by
  have hd := dichotomy hZ hc hε hfr hreg
  obtain ⟨q, hq, hA, hpos, hneg⟩ := collar_point hc hε hcol
  have h1 : 0 < crs u w → Z ∩ Metric.ball V ε = Wc V u w ∩ Metric.ball V ε := fun h =>
    hd.resolve_right (fun hR => by
      have hq' := hq
      rw [hR] at hq'
      exact hq'.1 ⟨hA, hpos h⟩)
  have h2 : crs u w < 0 → Z ∩ Metric.ball V ε = Rcl V u w ∩ Metric.ball V ε := fun h =>
    hd.resolve_left (fun hW => by
      have hq' := hq
      rw [hW] at hq'
      exact absurd hq'.1.2 (not_le.2 (hneg h)))
  refine ⟨⟨h1, fun hW => ?_⟩, ⟨h2, fun hR => ?_⟩⟩
  · rcases lt_or_gt_of_ne hc with h | h
    · exfalso
      have hq' := hq
      rw [hW] at hq'
      exact absurd hq'.1.2 (not_le.2 (hneg h))
    · exact h
  · rcases lt_or_gt_of_ne hc with h | h
    · exact h
    · exfalso
      have hq' := hq
      rw [hR] at hq'
      exact hq'.1 ⟨hA, hpos h⟩

/-! ## Loops: wedge at a vertex, and the angle-form Lemma 3 -/

/-- At a vertex `v j` of a simple loop whose region is `R.region`: counter-clockwise collar (interior on the left of the outgoing edge) and `0 < oriP`
give the local wedge (interior angle `< π`). -/
theorem wedge_of_ccw_convex {N : ℕ} (R : RegionDissection N) {n : ℕ} [NeZero n] (hn : 3 ≤ n) (P : SimpleLoop n)
    (hinj : Function.Injective P.v) (hreg : R.region = loopRegion P)
    (hcorner : ∀ i : Fin n, oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0) (j : Fin n)
    (hcol : LeftCollar R.region (P.v j) (P.v (j + 1) - P.v j))
    (hpos : 0 < oriP (P.v (j - 1)) (P.v j) (P.v (j + 1))) :
    ∃ ε : ℝ, 0 < ε ∧ R.region ∩ Metric.ball (P.v j) ε =
      Wc (P.v j) (P.v (j + 1) - P.v j) (P.v (j - 1) - P.v j) ∩ Metric.ball (P.v j) ε := by
  have ed := PolyHyp.toEdgeData (Erdos634.Laczkovich.L1990NC3.polyHyp_of_simpleLoop R hn P hinj hreg hcorner)
  obtain ⟨ε, hε, hfr⟩ := hfr_of_simpleLoop P hinj ed j
  have hZ : IsClosed R.region := (Erdos634.Laczkovich.L1990F6b.isCompact_region R).isClosed
  have hVfr : P.v j ∈ frontier R.region := ed.seg_front j (left_mem_segment ℝ _ _)
  have hreg' : P.v j ∈ closure (interior R.region) := region_regular R (hZ.frontier_subset hVfr)
  have hcrs : crs (P.v (j + 1) - P.v j) (P.v (j - 1) - P.v j) = oriP (P.v (j - 1)) (P.v j) (P.v (j + 1)) := crs_sw _ _ _
  have hc : crs (P.v (j + 1) - P.v j) (P.v (j - 1) - P.v j) ≠ 0 := by rw [hcrs]; exact hcorner j
  have key := (orientation_sign hZ hc hε hfr hreg' hcol).1
  exact ⟨ε, hε, key.1 (by rw [hcrs]; exact hpos)⟩

/-- **Lemma 3 (Laczkovich 1990), printed non-convex form, angle version for a simple polygon.**  Hypotheses at every vertex `v j` on the line `x = x1`:
the local sector of the region at `v j` is the closed wedge between the two edge rays (interior angle `< π`), and the printed clause (VS).  No `VertOK`,
no convex-set clause (CV) appears. -/
theorem lemma3_nc_print_angle {N : ℕ} (R : RegionDissection N) {n : ℕ} [NeZero n] (hn : 3 ≤ n) (P : SimpleLoop n)
    (hinj : Function.Injective P.v) (hreg : R.region = loopRegion P)
    (hcorner : ∀ i : Fin n, oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0)
    (F : Subfield ℝ) (hF : ∀ i, SlopeIn F (R.tile i)) {x1 : ℝ}
    (hwedge : ∀ j : Fin n, P.v j 0 = x1 → ∃ ε : ℝ, 0 < ε ∧ R.region ∩ Metric.ball (P.v j) ε =
      Wc (P.v j) (P.v (j + 1) - P.v j) (P.v (j - 1) - P.v j) ∩ Metric.ball (P.v j) ε)
    (hVS : ∀ j : Fin n, P.v j 0 = x1 → ∀ y1 y2 : ℝ, y1 < P.v j 1 → P.v j 1 < y2 → ∃ t, y1 < t ∧ t < y2 ∧ mkPt x1 t ∈ interior R.region)
    (hx1 : x1 ∈ absc R) (hlo : ∃ y ∈ absc R, y < x1) (hhi : ∃ z ∈ absc R, x1 < z) :
    Balance F (absc R) x1 := by
  refine Erdos634.Laczkovich.L1990Loc.lemma3_nc_print_simpleLoop R hn P hinj hreg hcorner F hF
    (fun j hj => ⟨?_, hVS j hj⟩) hx1 hlo hhi
  obtain ⟨ε, hε, h⟩ := hwedge j hj
  refine ⟨ε, hε, ?_⟩
  rw [h]
  exact (convex_Wc _ _ _).inter (convex_ball _ _)

/-- the same with the angle replaced by orientation data: counter-clockwise collar and `0 < oriP` at each vertex on the line. -/
theorem lemma3_nc_print_ccw {N : ℕ} (R : RegionDissection N) {n : ℕ} [NeZero n] (hn : 3 ≤ n) (P : SimpleLoop n)
    (hinj : Function.Injective P.v) (hreg : R.region = loopRegion P)
    (hcorner : ∀ i : Fin n, oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0)
    (F : Subfield ℝ) (hF : ∀ i, SlopeIn F (R.tile i)) {x1 : ℝ}
    (hccw : ∀ j : Fin n, P.v j 0 = x1 → LeftCollar R.region (P.v j) (P.v (j + 1) - P.v j))
    (hconv : ∀ j : Fin n, P.v j 0 = x1 → 0 < oriP (P.v (j - 1)) (P.v j) (P.v (j + 1)))
    (hVS : ∀ j : Fin n, P.v j 0 = x1 → ∀ y1 y2 : ℝ, y1 < P.v j 1 → P.v j 1 < y2 → ∃ t, y1 < t ∧ t < y2 ∧ mkPt x1 t ∈ interior R.region)
    (hx1 : x1 ∈ absc R) (hlo : ∃ y ∈ absc R, y < x1) (hhi : ∃ z ∈ absc R, x1 < z) :
    Balance F (absc R) x1 :=
  lemma3_nc_print_angle R hn P hinj hreg hcorner F hF
    (fun j hj => wedge_of_ccw_convex R hn P hinj hreg hcorner j (hccw j hj) (hconv j hj))
    hVS hx1 hlo hhi

end Erdos634.Draft.Wk23ConvexAngleBridge2

#print axioms Erdos634.Draft.Wk23ConvexAngleBridge2.v_not_on_other_edge
#print axioms Erdos634.Draft.Wk23ConvexAngleBridge2.hfr_of_simpleLoop
#print axioms Erdos634.Draft.Wk23ConvexAngleBridge2.region_regular
#print axioms Erdos634.Draft.Wk23ConvexAngleBridge2.orientation_sign
#print axioms Erdos634.Draft.Wk23ConvexAngleBridge2.wedge_of_ccw_convex
#print axioms Erdos634.Draft.Wk23ConvexAngleBridge2.lemma3_nc_print_angle
#print axioms Erdos634.Draft.Wk23ConvexAngleBridge2.lemma3_nc_print_ccw
