import Mathlib
import Erdos634.Draft.LaczFormalRG5GammaC
import Erdos634.Draft.LaczFormalGraphWalk
import Erdos634.CertGeom
import Erdos634.CertCoord
import Erdos634.SssCongruent

/-!
# Wk27L45Block: Laczkovich, DCG 48 (2012), Lemma 4.5, the printed same-side configuration `T`, `T'` as a Lean hypothesis block, with a real witness (2026-11-22)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 4.5), Beeson, Beeson-Zhang.

Printed Lemma 4.5: "Suppose that `c` is not a linear combination of `a` and `b` with nonnegative rational coefficients.  Let the segment `XY` belong to the union of the boundaries of the triangles, and let `T` and `T'`
be two triangles supported by `XY` and lying on the same side of `XY`.  Suppose that `T` and `T'` have a common vertex `V` on the segment `XY` and that `V` is either on the boundary of `A`, or is an inner point
of a side of a triangle.  If the side of `T` lying on `XY` equals `c` and the side of `T'` lying on `XY` is different from `c`, then there is an edge of `Gamma_c` starting from `V`."

* `Lemma45Block D X Y V i i' d`: the hypotheses, for a `CongruentRegionDissection D` (the tiles are `D.tile`; `a, b, c = slen D 0, 1, 2`).  "`T` supported by `XY`" is `TriStep (D.tile i) d U U'` (a side `UU'` of the tile along `d`, the tile
  on the left of `d`) with `U, U'` on the segment `XY`; "lying on the same side" is that both tiles use the SAME direction `d` (left of `d`); "common vertex `V`" is `V in {U, U'}` for both; the lengths are `dist U U'`.
  "`V` is on the boundary of `A`" is `V in frontier D.region`; "an inner point of a side of a triangle" is `V in openSegment` of two vertices of a tile.
* `Lemma45Concl D V`: `exists H, GcEdge D V H` (an edge of `Gamma_c` starts at `V`).  `Lemma45Statement` is the printed implication as a `Prop` (NOT proved here, not asserted).
* `lemma45_block_witness`: a real `CongruentRegionDissection 3` (three congruent right isosceles triangles with legs `sqrt 2`... model `T0 = (0,0),(2,0),(1,1)`, `a = b = sqrt 2`, `c = 2`) in which every field of the block holds, with
  `T = T0` (its hypotenuse `c` lies on the x-axis), `T' = (2+sqrt 2, 0),(2, sqrt 2),(2,0)` (a leg `sqrt 2 != c` on the x-axis), `V = (2,0)` on the boundary of the region, `XY = [(0,0), (2+sqrt 2, 0)]`.
  `c` is not a nonnegative rational combination of `a, b` (`2 = (p+q) sqrt 2` is impossible).

DECISION OWED (author): (1) the region of the witness is the NON-CONVEX quadrilateral `(0,0),(2+sqrt 2,0),(2,sqrt 2),(2,2)`; the print's `A` is a convex polygon, and the block is stated for any `CongruentRegionDissection`
(no convexity field).  A convex witness has not been found (named gap).  (2) `Lemma45Concl` is stated with `GcEdge` (the Lean `Gamma_c`), as in `Wk26L4678Print`; the conclusion is not proved or refuted here.
-/

namespace Erdos634.Draft.Wk27L45Block

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.CertCoord Erdos634.CertGeom Erdos634.TilePlacement
  Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.RG

/-- The hypotheses of the printed Lemma 4.5. -/
structure Lemma45Block {N : ℕ} (D : CongruentRegionDissection N) (X Y V : Plane) (i i' : Fin N) (d : V2) : Prop where
  hnc : ¬ ∃ p q : ℚ, 0 ≤ p ∧ 0 ≤ q ∧ slen D 2 = (p : ℝ) * slen D 0 + (q : ℝ) * slen D 1
  hXY : segment ℝ X Y ⊆ ⋃ j, frontier (D.tile j).carrier
  hne : i ≠ i'
  hT : ∃ U U' : Plane, TriStep (D.tile i) d U U' ∧ U ∈ segment ℝ X Y ∧ U' ∈ segment ℝ X Y ∧ (V = U ∨ V = U') ∧ dist U U' = slen D 2
  hT' : ∃ W W' : Plane, TriStep (D.tile i') d W W' ∧ W ∈ segment ℝ X Y ∧ W' ∈ segment ℝ X Y ∧ (V = W ∨ V = W') ∧ dist W W' ≠ slen D 2
  hV : V ∈ frontier D.region ∨ ∃ (j : Fin N) (k k' : Fin 3), k ≠ k' ∧ V ∈ openSegment ℝ ((D.tile j).pts k) ((D.tile j).pts k')

/-- The conclusion of the printed Lemma 4.5: an edge of `Gamma_c` starts from `V`. -/
def Lemma45Concl {N : ℕ} (D : CongruentRegionDissection N) (V : Plane) : Prop := ∃ H : Plane, GcEdge D V H

/-- The printed Lemma 4.5 as a statement (about `CongruentRegionDissection`s; NOT proved here). -/
def Lemma45Statement : Prop :=
  ∀ (N : ℕ) (D : CongruentRegionDissection N) (X Y V : Plane) (i i' : Fin N) (d : V2),
    Lemma45Block D X Y V i i' d → Lemma45Concl D V

/-! ## helper lemmas -/

theorem ge_of_forall_pts_ge {t : Tri} (f : Plane →ᵃ[ℝ] ℝ) {c : ℝ} (h : ∀ k, c ≤ f (t.pts k)) : ∀ x ∈ t.carrier, c ≤ f x := by
  have hconv : Convex ℝ (f ⁻¹' Set.Ici c) := (convex_Ici c).affine_preimage f
  have hsub : t.carrier ⊆ f ⁻¹' Set.Ici c := convexHull_min (Set.range_subset_iff.mpr h) hconv
  exact fun x hx => hsub hx

theorem mem_frontier_of_ge {S : Set Plane} {x : Plane} (hx : x ∈ S) (f : Plane →ᵃ[ℝ] ℝ) (hf : f.linear ≠ 0) {c : ℝ}
    (hS : ∀ y ∈ S, c ≤ f y) (hfx : f x = c) : x ∈ frontier S := by
  refine ⟨subset_closure hx, fun hint => ?_⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  obtain ⟨ε, hε, hb⟩ := hint
  obtain ⟨w, hw⟩ : ∃ w : Plane, f.linear w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hf (LinearMap.ext fun z => by simpa using hcon z)
  obtain ⟨w', hw'⟩ : ∃ w' : Plane, f.linear w' < 0 := by
    rcases lt_or_gt_of_ne hw with h | h
    · exact ⟨w, h⟩
    · exact ⟨-w, by rw [map_neg]; linarith⟩
  set t : ℝ := ε / (2 * (‖w'‖ + 1)) with ht
  have hn1 : 0 < ‖w'‖ + 1 := by positivity
  have ht0 : 0 < t := by positivity
  have hmem : t • w' + x ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    rw [ht]
    have : ε / (2 * (‖w'‖ + 1)) * ‖w'‖ ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [norm_nonneg w']
    linarith
  have h1 := hS _ (hb hmem)
  have e : f (t • w' + x) = f x + t * f.linear w' := by
    have := f.map_vadd x (t • w')
    simp only [vadd_eq_add] at this
    rw [this, map_smul]
    simp [add_comm]
  rw [e, hfx] at h1
  nlinarith [mul_neg_of_pos_of_neg ht0 hw']

theorem eq_of_sq_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) : x = y := by
  calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx).symm
    _ = Real.sqrt (y ^ 2) := by rw [h]
    _ = y := Real.sqrt_sq hy

theorem dist_mkPt_eq (a b c d e f g h : ℝ) (hh : (a - c) ^ 2 + (b - d) ^ 2 = (e - g) ^ 2 + (f - h) ^ 2) :
    dist (mkPt a b) (mkPt c d) = dist (mkPt e f) (mkPt g h) := by
  apply eq_of_sq_eq dist_nonneg dist_nonneg
  rw [dist_sq_mkPt, dist_sq_mkPt]
  exact hh

/-! ## the witness -/

noncomputable def r2 : ℝ := Real.sqrt 2

theorem hr2 : r2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem r2_pos : 0 < r2 := Real.sqrt_pos.mpr (by norm_num)

theorem hdet0 : det3 0 0 2 0 1 1 ≠ 0 := by norm_num [det3]
theorem hdet1 : det3 2 0 2 2 1 1 ≠ 0 := by norm_num [det3]
theorem hdet2 : det3 (2 + r2) 0 2 r2 2 0 ≠ 0 := by
  unfold det3
  have := hr2
  intro h
  nlinarith

noncomputable def T0 : Tri := mkTri 0 0 2 0 1 1 hdet0
noncomputable def T1 : Tri := mkTri 2 0 2 2 1 1 hdet1
noncomputable def T2 : Tri := mkTri (2 + r2) 0 2 r2 2 0 hdet2

theorem T0_pts : ∀ k, T0.pts k = ![mkPt 0 0, mkPt 2 0, mkPt 1 1] k := fun k => by simp [T0]
theorem T1_pts : ∀ k, T1.pts k = ![mkPt 2 0, mkPt 2 2, mkPt 1 1] k := fun k => by simp [T1]
theorem T2_pts : ∀ k, T2.pts k = ![mkPt (2 + r2) 0, mkPt 2 r2, mkPt 2 0] k := fun k => by simp [T2]

theorem T1_cong : T1.Congruent T0 := by
  refine Erdos634.SssCongruent.congruent_of_dist_three ?_ ?_ ?_
  · simp only [T0_pts, T1_pts]; exact dist_mkPt_eq _ _ _ _ _ _ _ _ (by norm_num)
  · simp only [T0_pts, T1_pts]; exact dist_mkPt_eq _ _ _ _ _ _ _ _ (by norm_num)
  · simp only [T0_pts, T1_pts]; exact dist_mkPt_eq _ _ _ _ _ _ _ _ (by norm_num)

theorem T2_cong : T2.Congruent T0 := by
  have h := hr2
  refine Erdos634.SssCongruent.congruent_of_dist_three ?_ ?_ ?_
  · simp only [T0_pts, T2_pts]; exact dist_mkPt_eq _ _ _ _ _ _ _ _ (by linear_combination 2 * h)
  · simp only [T0_pts, T2_pts]; exact dist_mkPt_eq _ _ _ _ _ _ _ _ (by linear_combination h)
  · simp only [T0_pts, T2_pts]; exact dist_mkPt_eq _ _ _ _ _ _ _ _ (by linear_combination h)

theorem T0_cong : T0.Congruent T0 := Erdos634.SssCongruent.congruent_of_dist (fun _ _ => rfl)

theorem sep01 : Disjoint (interior T0.carrier) (interior T1.carrier) := by
  refine interiors_disjoint_of_separating (lineFun 1 1 2 0) (lineFun_linear_ne_zero (Or.inl (by norm_num))) 0 ?_ ?_
  · apply le_of_forall_pts_le
    intro k; fin_cases k <;> simp [T0_pts, lineFun_apply]
  · apply ge_of_forall_pts_ge
    intro k; fin_cases k <;> simp [T1_pts, lineFun_apply] <;> norm_num

theorem sep12 : Disjoint (interior T1.carrier) (interior T2.carrier) := by
  refine interiors_disjoint_of_separating (lineFun 2 1 2 0) (lineFun_linear_ne_zero (Or.inr (by norm_num))) 0 ?_ ?_
  · apply le_of_forall_pts_le
    intro k; fin_cases k <;> simp [T1_pts, lineFun_apply] <;> norm_num
  · apply ge_of_forall_pts_ge
    intro k; fin_cases k <;> simp [T2_pts, lineFun_apply] <;> nlinarith [r2_pos]

theorem sep02 : Disjoint (interior T0.carrier) (interior T2.carrier) := by
  refine interiors_disjoint_of_separating (lineFun 2 1 2 0) (lineFun_linear_ne_zero (Or.inr (by norm_num))) 0 ?_ ?_
  · apply le_of_forall_pts_le
    intro k; fin_cases k <;> simp [T0_pts, lineFun_apply] <;> norm_num
  · apply ge_of_forall_pts_ge
    intro k; fin_cases k <;> simp [T2_pts, lineFun_apply] <;> nlinarith [r2_pos]

noncomputable def D3 : CongruentRegionDissection 3 where
  region := ⋃ i, (![T0, T1, T2] i).carrier
  tile := ![T0, T1, T2]
  covers := rfl
  interiors_disjoint := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact sep01
    · exact sep02
    · exact sep01.symm
    · exact absurd rfl hij
    · exact sep12
    · exact sep02.symm
    · exact sep12.symm
    · exact absurd rfl hij
  model := T0
  tiles_congruent := by
    intro i
    fin_cases i
    · exact T0_cong
    · exact T1_cong
    · exact T2_cong

theorem D3_tile0 : D3.tile 0 = T0 := rfl
theorem D3_tile1 : D3.tile 1 = T1 := rfl
theorem D3_tile2 : D3.tile 2 = T2 := rfl

theorem D3_slen0 : slen D3 0 = r2 := by
  show dist (T0.pts (0 + 1)) (T0.pts (0 + 2)) = r2
  have e1 : ((0 : Fin 3) + 1) = 1 := by decide
  have e2 : ((0 : Fin 3) + 2) = 2 := by decide
  rw [e1, e2, T0_pts, T0_pts]
  simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]
  apply eq_of_sq_eq dist_nonneg r2_pos.le
  rw [dist_sq_mkPt, hr2]; norm_num

theorem D3_slen1 : slen D3 1 = r2 := by
  show dist (T0.pts (1 + 1)) (T0.pts (1 + 2)) = r2
  have e1 : ((1 : Fin 3) + 1) = 2 := by decide
  have e2 : ((1 : Fin 3) + 2) = 0 := by decide
  rw [e1, e2, T0_pts, T0_pts]
  simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]
  apply eq_of_sq_eq dist_nonneg r2_pos.le
  rw [dist_sq_mkPt, hr2]; norm_num

theorem D3_slen2 : slen D3 2 = 2 := by
  show dist (T0.pts (2 + 1)) (T0.pts (2 + 2)) = 2
  have e1 : ((2 : Fin 3) + 1) = 0 := by decide
  have e2 : ((2 : Fin 3) + 2) = 1 := by decide
  rw [e1, e2, T0_pts, T0_pts]
  simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]
  apply eq_of_sq_eq dist_nonneg (by norm_num)
  rw [dist_sq_mkPt]; norm_num

theorem not_comb : ¬ ∃ p q : ℚ, 0 ≤ p ∧ 0 ≤ q ∧ slen D3 2 = (p : ℝ) * slen D3 0 + (q : ℝ) * slen D3 1 := by
  rintro ⟨p, q, hp, hq, h⟩
  rw [D3_slen0, D3_slen1, D3_slen2] at h
  have hs : ((p + q : ℚ) : ℝ) * r2 = 2 := by push_cast; linarith
  have hpq : (p + q : ℚ) ≠ 0 := by
    intro h0
    rw [h0] at hs
    simp at hs
  have : r2 = ((2 / (p + q) : ℚ) : ℝ) := by
    have hne : ((p + q : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hpq
    push_cast at hne ⊢
    field_simp
    push_cast at hs
    linarith
  exact irrational_sqrt_two ⟨_, this.symm⟩

theorem frontier_x (S : Set Plane) (x : Plane) (hx : x ∈ S) (h0 : x 1 = 0) (hS : ∀ y ∈ S, 0 ≤ y 1) : x ∈ frontier S :=
  mem_frontier_of_ge hx (lineFun 0 0 1 0) (lineFun_linear_ne_zero (Or.inl (by norm_num))) (c := 0)
    (fun y hy => by simpa [lineFun_apply] using hS y hy) (by simp [lineFun_apply, h0])

theorem T0_y : ∀ y ∈ T0.carrier, 0 ≤ y 1 := by
  have := ge_of_forall_pts_ge (t := T0) (lineFun 0 0 1 0) (c := 0) (fun k => by fin_cases k <;> simp [T0_pts, lineFun_apply])
  intro y hy; simpa [lineFun_apply] using this y hy

theorem T1_y : ∀ y ∈ T1.carrier, 0 ≤ y 1 := by
  have := ge_of_forall_pts_ge (t := T1) (lineFun 0 0 1 0) (c := 0) (fun k => by fin_cases k <;> simp [T1_pts, lineFun_apply])
  intro y hy; simpa [lineFun_apply] using this y hy

theorem T2_y : ∀ y ∈ T2.carrier, 0 ≤ y 1 := by
  have := ge_of_forall_pts_ge (t := T2) (lineFun 0 0 1 0) (c := 0) (fun k => by fin_cases k <;> simp [T2_pts, lineFun_apply] <;> linarith [r2_pos])
  intro y hy; simpa [lineFun_apply] using this y hy

theorem region_y : ∀ y ∈ D3.region, 0 ≤ y 1 := by
  intro y hy
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
  fin_cases i
  · exact T0_y y hi
  · exact T1_y y hi
  · exact T2_y y hi

theorem hXY_D3 : segment ℝ (mkPt 0 0) (mkPt (2 + r2) 0) ⊆ ⋃ j, frontier (D3.tile j).carrier := by
  intro p hp
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
  have hb' : a = 1 - b := by linarith
  subst hb'
  have hr := r2_pos
  set x : ℝ := b * (2 + r2) with hx
  have hx0 : 0 ≤ x := by rw [hx]; exact mul_nonneg hb (by linarith)
  have hb1 : b ≤ 1 := by linarith
  have hx1 : x ≤ 2 + r2 := by rw [hx]; nlinarith
  have hpx : (1 - b) • mkPt 0 0 + b • mkPt (2 + r2) 0 = mkPt x 0 := by
    ext i; fin_cases i <;> simp [hx, mkPt]
  rw [hpx]
  rw [Set.mem_iUnion]
  by_cases hle : x ≤ 2
  · refine ⟨0, ?_⟩
    rw [D3_tile0]
    apply frontier_x _ _ _ (by simp) T0_y
    apply mem_carrier_of_combo T0 _ ![1 - x / 2, x / 2, 0]
    · simp
    · intro k
      fin_cases k
      · simp; linarith
      · simp; linarith
      · simp
    · ext i
      fin_cases i
      · simp [T0_pts]
      · simp [T0_pts]
  · refine ⟨2, ?_⟩
    rw [D3_tile2]
    push Not at hle
    apply frontier_x _ _ _ (by simp) T2_y
    have hq0 : 0 ≤ (x - 2) / r2 := div_nonneg (by linarith) hr.le
    have hq1 : (x - 2) / r2 ≤ 1 := by rw [div_le_one hr]; linarith
    apply mem_carrier_of_combo T2 _ ![(x - 2) / r2, 0, 1 - (x - 2) / r2]
    · simp
    · intro k
      fin_cases k
      · simpa using hq0
      · simp
      · simp; linarith
    · ext i
      fin_cases i
      · simp [T2_pts]
        field_simp
        ring
      · simp [T2_pts]

/-! ## the block holds in the witness -/

theorem lemma45_block_witness : ∃ (D : CongruentRegionDissection 3) (X Y V : Plane) (i i' : Fin 3) (d : V2), Lemma45Block D X Y V i i' d := by
  refine ⟨D3, mkPt 0 0, mkPt (2 + r2) 0, mkPt 2 0, 0, 2, (1, 0), ?_⟩
  have hr := r2_pos
  refine ⟨not_comb, hXY_D3, by decide, ?_, ?_, ?_⟩
  · -- T = T0: hypotenuse (0,0)-(2,0) on the x-axis, apex (1,1) on the left of d = (1,0)
    refine ⟨mkPt 0 0, mkPt 2 0, ?_, ?_, ?_, Or.inr rfl, ?_⟩
    · refine ⟨0, 1, 2, ?_, ?_, by decide, by decide, by decide, ?_, ?_⟩
      · rfl
      · rfl
      · show Par (toV2 (mkPt 2 0 - mkPt 0 0)) (1, 0)
        simp [Par, crs, dt, toV2, mkPt]
      · show 0 < crs (1, 0) (toV2 ((T0.pts 2) - mkPt 0 0))
        rw [T0_pts]
        simp [crs, toV2, mkPt]
    · exact ⟨1, 0, by norm_num, by norm_num, by norm_num, by ext i; fin_cases i <;> simp [mkPt]⟩
    · refine ⟨1 - 2 / (2 + r2), 2 / (2 + r2), ?_, ?_, ?_, ?_⟩
      · rw [sub_nonneg, div_le_one (by linarith)]; linarith
      · positivity
      · ring
      · ext i; fin_cases i <;> simp [mkPt] <;> field_simp
    · rw [D3_slen2, dist_comm]
      show dist (mkPt 2 0) (mkPt 0 0) = 2
      apply eq_of_sq_eq dist_nonneg (by norm_num)
      rw [dist_sq_mkPt]; norm_num
  · -- T' = T2: leg (2,0)-(2+sqrt 2,0) on the x-axis
    refine ⟨mkPt 2 0, mkPt (2 + r2) 0, ?_, ?_, ?_, Or.inl rfl, ?_⟩
    · refine ⟨2, 0, 1, ?_, ?_, by decide, by decide, by decide, ?_, ?_⟩
      · rfl
      · rfl
      · show Par (toV2 (mkPt (2 + r2) 0 - mkPt 2 0)) (1, 0)
        simp [Par, crs, dt, toV2, mkPt]
        exact hr
      · show 0 < crs (1, 0) (toV2 ((T2.pts 1) - mkPt 2 0))
        rw [T2_pts]
        simp [crs, toV2, mkPt]
        exact hr
    · refine ⟨1 - 2 / (2 + r2), 2 / (2 + r2), ?_, ?_, ?_, ?_⟩
      · rw [sub_nonneg, div_le_one (by linarith)]; linarith
      · positivity
      · ring
      · ext i; fin_cases i <;> simp [mkPt] <;> field_simp
    · exact ⟨0, 1, by norm_num, by norm_num, by norm_num, by ext i; fin_cases i <;> simp [mkPt]⟩
    · rw [D3_slen2]
      intro h
      have : dist (mkPt 2 0) (mkPt (2 + r2) 0) = r2 := by
        apply eq_of_sq_eq dist_nonneg hr.le
        rw [dist_sq_mkPt, hr2]; ring_nf; rw [hr2]
      rw [this] at h
      have h2 := hr2
      rw [h] at h2
      norm_num at h2
  · left
    exact frontier_x D3.region (mkPt 2 0) (by
        show mkPt 2 0 ∈ ⋃ i, (![T0, T1, T2] i).carrier
        rw [Set.mem_iUnion]; exact ⟨0, by
          show mkPt 2 0 ∈ T0.carrier
          apply mem_carrier_of_combo T0 _ ![0, 1, 0]
          · simp
          · intro k; fin_cases k <;> simp
          · ext i; fin_cases i <;> simp [T0_pts]⟩) (by simp) region_y

end Erdos634.Draft.Wk27L45Block

#print axioms Erdos634.Draft.Wk27L45Block.lemma45_block_witness
