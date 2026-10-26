import Mathlib
import Erdos634.Draft.BRPFW4Def
import Erdos634.Draft.BeesonCor6
import Erdos634.AngleSumDissection

/-!
# BRPF W4, session S1: witness that the hypotheses `CRun`, `StoppedAt`, `Tile1` of the printed Lemmas 32-34 are satisfiable on a real dissection

NOTE, UNAUDITED.  Credit: Beeson-Rosu (Def. 11.1, Lemmas 32-34), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.

The one-tile dissection of the tile `(a, b, c) = (2, 3, 4)` (`k = 2`, `m = 1`): vertices `U = (0,0)`, `(4,0)`, `W = (21/8, sqrt 135 / 8)`; `e = (1,0)`, `j0 = W/3`.
`CRun D 4 U e 1` (one `c` edge on the side), `StoppedAt` (the run ends at a vertex of `T`), `Tile1` (alpha at `U`, `localAngle U = alphaT 1 2 = arccos (7/8)`).
Honest scope: `n = 1`, so Lemma 32 (needs `1 <= r < s <= n`) is vacuous here; the witness shows the Def. 11.1 predicates are not empty, not that the lemmas' conclusions are tested.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.CertCoord Erdos634.BaseBetaTargetCoord Erdos634.Draft.SideRun Erdos634.MarchInduction

namespace Erdos634.Draft.BRPFW4

noncomputable def s135 : ℝ := Real.sqrt 135

theorem s135_sq : s135 ^ 2 = 135 := Real.sq_sqrt (by norm_num)
theorem s135_pos : 0 < s135 := Real.sqrt_pos.mpr (by norm_num)

theorem tw_det : det3 0 0 4 0 (21 / 8) (s135 / 8) ≠ 0 := by
  unfold det3; have := s135_pos; intro h; nlinarith

noncomputable def tw : Tri := mkTri 0 0 4 0 (21 / 8) (s135 / 8) tw_det

theorem tw_pts0 : tw.pts 0 = mkPt 0 0 := rfl
theorem tw_pts1 : tw.pts 1 = mkPt 4 0 := rfl
theorem tw_pts2 : tw.pts 2 = mkPt (21 / 8) (s135 / 8) := rfl

noncomputable def twD : CongruentDissection 1 := Erdos634.BeesonCor6.oneTile tw

theorem dist_mk (a b c d : ℝ) : dist (mkPt a b) (mkPt c d) = Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

theorem cos_alpha_tw : Real.cos (cornerAngle (tw.pts 1) (tw.pts 0) (tw.pts 2)) = 7 / 8 := by
  have h := EuclideanGeometry.law_cos (tw.pts 1) (tw.pts 0) (tw.pts 2)
  have d12 : dist (tw.pts 1) (tw.pts 2) = 2 := by
    rw [tw_pts1, tw_pts2, dist_mk, show ((4 : ℝ) - 21 / 8) ^ 2 + (0 - s135 / 8) ^ 2 = 2 ^ 2 by
      have := s135_sq; nlinarith]
    exact Real.sqrt_sq (by norm_num)
  have d10 : dist (tw.pts 1) (tw.pts 0) = 4 := by
    rw [tw_pts1, tw_pts0, dist_mk, show ((4 : ℝ) - 0) ^ 2 + (0 - 0) ^ 2 = 4 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have d20 : dist (tw.pts 2) (tw.pts 0) = 3 := by
    rw [tw_pts2, tw_pts0, dist_mk, show ((21 : ℝ) / 8 - 0) ^ 2 + (s135 / 8 - 0) ^ 2 = 3 ^ 2 by
      have := s135_sq; nlinarith]
    exact Real.sqrt_sq (by norm_num)
  rw [d12, d10, d20] at h
  unfold cornerAngle
  nlinarith

theorem alpha_tw : cornerAngle (tw.pts 1) (tw.pts 0) (tw.pts 2) = alphaT 1 2 := by
  obtain ⟨a', ha'⟩ : ∃ a', a' = cornerAngle (tw.pts 1) (tw.pts 0) (tw.pts 2) := ⟨_, rfl⟩
  rw [← ha']
  have hc : Real.cos a' = 7 / 8 := by rw [ha']; exact cos_alpha_tw
  have hbeta : modelBeta (1 : ℝ) 2 = Real.arccos (11 / 16) := by
    unfold modelBeta baseLen Nq; norm_num
  have hb' : Real.cos (modelBeta (1 : ℝ) 2) = 11 / 16 := by
    rw [hbeta, Real.cos_arccos (by norm_num) (by norm_num)]
  have hbl : modelBeta (1 : ℝ) 2 ≤ Real.pi / 2 := by
    rw [hbeta]
    have := Real.arccos_le_pi_div_two.mpr (show (0 : ℝ) ≤ 11 / 16 by norm_num)
    exact this
  have hb0 : 0 ≤ modelBeta (1 : ℝ) 2 := by rw [hbeta]; exact Real.arccos_nonneg _
  have ha0 : 0 ≤ a' := by rw [ha']; exact EuclideanGeometry.angle_nonneg _ _ _
  have hapi : a' ≤ Real.pi := by rw [ha']; exact EuclideanGeometry.angle_le_pi _ _ _
  have hlt : a' < Real.pi / 3 := by
    by_contra h; push_neg at h
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hapi h
    rw [Real.cos_pi_div_three, hc] at this; norm_num at this
  have c3 : Real.cos (3 * a') = 7 / 128 := by rw [Real.cos_three_mul, hc]; norm_num
  have c2 : Real.cos (Real.pi - 2 * modelBeta (1 : ℝ) 2) = 7 / 128 := by
    rw [Real.cos_pi_sub, Real.cos_two_mul, hb']; norm_num
  have hpi := Real.pi_pos
  have := Real.injOn_cos ⟨by positivity, by linarith⟩ ⟨by linarith, by linarith⟩ (c3.trans c2.symm)
  unfold alphaT modelAlpha
  push_cast
  linarith

noncomputable def e1 : Plane := mkPt 1 0
noncomputable def j1 : Plane := mkPt (7 / 8) (s135 / 24)

theorem norm_e1 : ‖e1‖ = 1 := by
  unfold e1
  rw [← dist_zero_right]
  have : (0 : Plane) = mkPt 0 0 := by apply plane_ext <;> simp [mkPt]
  rw [this, dist_mk]; simp

theorem cross_e1_j1 : 0 < cross e1 j1 := by
  unfold cross e1 j1; simp [mkPt]; linarith [s135_pos]

theorem pts_U : mkPt 0 0 + (((0 : ℕ) : ℝ) * ((2 : ℕ) ^ 2 : ℝ)) • e1 = tw.pts 0 := by
  apply plane_ext <;> simp [tw_pts0, e1, mkPt]

theorem pts_V : mkPt 0 0 + ((((0 : ℕ) : ℝ) + 1) * ((2 : ℕ) ^ 2 : ℝ)) • e1 = tw.pts 1 := by
  apply plane_ext <;> simp [tw_pts1, e1, mkPt] <;> norm_num

theorem pts_W : mkPt 0 0 + (((2 : ℕ) ^ 2 : ℝ) - ((1 : ℕ) ^ 2 : ℝ)) • j1 = tw.pts 2 := by
  apply plane_ext
  · simp [tw_pts2, j1, mkPt]; norm_num
  · simp [tw_pts2, j1, mkPt]; ring

theorem hasV_tw : HasV twD 0 (tw.pts 0) (tw.pts 1) (tw.pts 2) :=
  ⟨0, 1, 2, by decide, by decide, by decide, rfl, rfl, rfl⟩

theorem crun_witness : CRun twD ((2 : ℕ) ^ 2 : ℝ) (mkPt 0 0) e1 1 := by
  refine ⟨fun _ => 0, fun i hi => ?_⟩
  have : i = 0 := by omega
  subst this
  refine ⟨tw.pts 2, ?_, ?_⟩
  · rw [pts_U, pts_V]; exact hasV_tw
  · rw [tw_pts2]; unfold cross e1; simp [mkPt]; linarith [s135_pos]

theorem stopped_witness : StoppedAt twD (gammaT 1 2) (mkPt 0 0 + (((1 : ℕ) : ℝ) * ((2 : ℕ) ^ 2 : ℝ)) • e1) e1 := by
  left
  refine ⟨1, ?_⟩
  have h : twD.target.pts 1 = tw.pts 1 := rfl
  rw [h, tw_pts1]; apply plane_ext <;> simp [e1, mkPt] <;> norm_num

theorem tile1_witness : Tile1 twD (alphaT 1 2) ((2 : ℕ) ^ 2 : ℝ) (((2 : ℕ) ^ 2 : ℝ) - ((1 : ℕ) ^ 2 : ℝ)) (mkPt 0 0) e1 j1 := by
  refine ⟨cross_e1_j1, 0, ?_, ?_⟩
  · have h1 : mkPt 0 0 + ((2 : ℕ) ^ 2 : ℝ) • e1 = tw.pts 1 := by
      apply plane_ext <;> simp [tw_pts1, e1, mkPt] <;> norm_num
    rw [pts_W, h1]
    have h0 : (mkPt 0 0 : Plane) = tw.pts 0 := rfl
    rw [h0]; exact hasV_tw
  · show tw.localAngle (mkPt 0 0) = _
    have h0 : (mkPt 0 0 : Plane) = tw.pts 0 := rfl
    rw [h0, Tri.localAngle_vertex]
    exact alpha_tw

end Erdos634.Draft.BRPFW4

#print axioms Erdos634.Draft.BRPFW4.alpha_tw
#print axioms Erdos634.Draft.BRPFW4.crun_witness
#print axioms Erdos634.Draft.BRPFW4.stopped_witness
#print axioms Erdos634.Draft.BRPFW4.tile1_witness
