import Erdos634.Draft.BeesonFan3L74
import Erdos634.Draft.BeesonFan2L74Wit

/-!
# VertexFan 3, part 2: witness for `l74_full` / `l74_shape`

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Lemma 7.4), Laczkovich, Beeson-Zhang.
All hypotheses of `l74_full` (right tile with `c = 1`, isosceles target, base angle at `A` = model angle `beta`, `lam = sqrt 2`) hold on
the 4-tile ladder `witD` of `BeesonFan2L74Wit`.  So the conclusion is not vacuous (here the first alternative holds).
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.EdgeWordConversion Erdos634.Subdivision Erdos634.BeesonFan2

namespace Erdos634.BeesonFan3

private theorem ang_eq {p q r p' q' r' : Plane}
    (h : Real.cos (EuclideanGeometry.angle p q r) = Real.cos (EuclideanGeometry.angle p' q' r')) :
    EuclideanGeometry.angle p q r = EuclideanGeometry.angle p' q' r' :=
  Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩ h

theorem l74_shape_witness :
    ∃ (lam : ℝ), Irrational lam ∧ 0 < lam ∧ 2 * lam ^ 2 = ((2 * 2 : ℕ) : ℝ) ∧
      sideLen witD 0 ^ 2 + sideLen witD 1 ^ 2 = sideLen witD 2 ^ 2 ∧ sideLen witD 2 = 1 ∧
      dist (witD.target.pts 0) (witD.target.pts 1) = dist (witD.target.pts 1) (witD.target.pts 2) ∧
      EuclideanGeometry.angle (witD.target.pts 1) (witD.target.pts 0) (witD.target.pts 2) =
        EuclideanGeometry.angle (witD.model.pts 1) (witD.model.pts 0) (witD.model.pts 2) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hT0 : witD.target.pts 0 = mkPt 0 0 := rfl
  have hT1 : witD.target.pts 1 = mkPt 1 1 := by
    show P (mkPt 0 0) (mkPt (1 / 2) (1 / 2)) (mkPt 1 0) 2 0 = mkPt 1 1
    ext i; fin_cases i <;> simp [P] <;> norm_num
  have hT2 : witD.target.pts 2 = mkPt 2 0 := by
    show P (mkPt 0 0) (mkPt (1 / 2) (1 / 2)) (mkPt 1 0) 0 2 = mkPt 2 0
    ext i; fin_cases i <;> simp [P] <;> norm_num
  have hM0 : witD.model.pts 0 = mkPt 0 0 := rfl
  have hM1 : witD.model.pts 1 = mkPt (1 / 2) (1 / 2) := rfl
  have hM2 : witD.model.pts 2 = mkPt 1 0 := rfl
  have d01 : dist (mkPt 0 0) (mkPt 1 1) = Real.sqrt 2 :=
    Erdos634.Draft.FluxWitness.dist_of_sq' hs0.le (by rw [dist_sq_mkPt]; norm_num)
  have d12 : dist (mkPt 1 1) (mkPt 2 0) = Real.sqrt 2 :=
    Erdos634.Draft.FluxWitness.dist_of_sq' hs0.le (by rw [dist_sq_mkPt]; norm_num)
  have d20 : dist (mkPt 2 0) (mkPt 0 0) = 2 :=
    Erdos634.Draft.FluxWitness.dist_of_sq' (by norm_num) (by rw [dist_sq_mkPt]; norm_num)
  have e01 : dist (mkPt 0 0) (mkPt (1 / 2) (1 / 2)) = Real.sqrt 2 / 2 :=
    Erdos634.Draft.FluxWitness.dist_of_sq' (by positivity) (by rw [dist_sq_mkPt]; nlinarith)
  have e12 : dist (mkPt (1 / 2) (1 / 2)) (mkPt 1 0) = Real.sqrt 2 / 2 :=
    Erdos634.Draft.FluxWitness.dist_of_sq' (by positivity) (by rw [dist_sq_mkPt]; nlinarith)
  have e20 : dist (mkPt 1 0) (mkPt 0 0) = 1 :=
    Erdos634.Draft.FluxWitness.dist_of_sq' (by norm_num) (by rw [dist_sq_mkPt]; norm_num)
  have sa : sideLen witD 0 = Real.sqrt 2 / 2 := by show dist (witD.model.pts 0) (witD.model.pts 1) = _; rw [hM0, hM1, e01]
  have sb : sideLen witD 1 = Real.sqrt 2 / 2 := by show dist (witD.model.pts 1) (witD.model.pts 2) = _; rw [hM1, hM2, e12]
  have sc : sideLen witD 2 = 1 := by show dist (witD.model.pts 2) (witD.model.pts 0) = _; rw [hM2, hM0, e20]
  refine ⟨Real.sqrt 2, irrational_sqrt_two, hs0, by push_cast; linarith, ?_, sc, ?_, ?_⟩
  · rw [sa, sb, sc]; nlinarith
  · rw [hT0, hT1, hT2, d01, d12]
  · apply ang_eq
    have l1 := EuclideanGeometry.law_cos (witD.target.pts 1) (witD.target.pts 0) (witD.target.pts 2)
    have l2 := EuclideanGeometry.law_cos (witD.model.pts 1) (witD.model.pts 0) (witD.model.pts 2)
    rw [hT0, hT1, hT2, dist_comm (mkPt 1 1) (mkPt 0 0), d01, d12, d20] at l1
    rw [hM0, hM1, hM2, dist_comm (mkPt (1 / 2) (1 / 2)) (mkPt 0 0), e01, e12, e20] at l2
    have k1 : Real.sqrt 2 * Real.cos (EuclideanGeometry.angle (mkPt 1 1) (mkPt 0 0) (mkPt 2 0)) = 1 := by linarith
    have k2 : Real.sqrt 2 * Real.cos (EuclideanGeometry.angle (mkPt (1 / 2) (1 / 2)) (mkPt 0 0) (mkPt 1 0)) = 1 := by linarith
    rw [hT0, hT1, hT2, hM0, hM1, hM2]
    exact mul_left_cancel₀ hs0.ne' (k1.trans k2.symm)

end Erdos634.BeesonFan3

#print axioms Erdos634.BeesonFan3.l74_shape_witness
