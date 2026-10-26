import Mathlib
import Erdos634.Draft.BRPFC
import Erdos634.Draft.BeesonFan10Wit35
import Erdos634.Draft.ThmDScale

/-!
# BRPF C witness: the hypotheses of `BRPFC.lemma35_unc` hold (integer tile `(2,3,4)`, `k = 2`, `m = 1`) on the 44-tiling scaled by `1/8`

NOTE, UNAUDITED.  Credit: Beeson-Rosu (Lemma 35), Beeson, Zhang, Laczkovich, Bonfioli, Paliy, Herdt.  The kernel-checked 44-tiling
(`Tiling44Bridge.dissection`, isosceles `(beta, beta, 3 alpha)` by `(16, 24, 32)`) is scaled by `1/8` to the integer tile `(2, 3, 4)`.  Here `N = 44 = 2^2 (3*4 - 1)`, `j = 2`.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Draft.BeesonFan10 Erdos634.Realizable

noncomputable section

namespace Erdos634.Draft.BRPFC

set_option maxHeartbeats 1600000 in
theorem lemma35_unc_applies_44 :
    ∃ (D : CongruentDissection Tiling44.tiles.length),
      dist (D.model.pts 1) (D.model.pts 2) = ((2 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ∧
      dist (D.model.pts 0) (D.model.pts 2) = ((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2 ∧
      dist (D.model.pts 0) (D.model.pts 1) = ((2 : ℕ) : ℝ) ^ 2 ∧
      dist (D.target.pts 2) (D.target.pts 0) = dist (D.target.pts 1) (D.target.pts 2) ∧
      cornerAngle (D.target.pts 2) (D.target.pts 1) (D.target.pts 0) = mA D 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set D0 := Erdos634.Tiling44Bridge.dissection with hD0
  obtain ⟨s01', s12', s20'⟩ := Erdos634.Tiling44Bridge.model_sides_exact
  have s01 : dist (D0.model.pts 0) (D0.model.pts 1) ^ 2 = 256 := s01'
  have s12 : dist (D0.model.pts 1) (D0.model.pts 2) ^ 2 = 576 := s12'
  have s20 : dist (D0.model.pts 2) (D0.model.pts 0) ^ 2 = 1024 := s20'
  set D := D0.relabelModel (Equiv.addRight (2 : Fin 3)) with hD
  have e1 : (1 + 2 : Fin 3) = 0 := by decide
  have e2 : (2 + 2 : Fin 3) = 1 := by decide
  have e3 : (0 + 2 : Fin 3) = 2 := by decide
  have v01 : dist (D0.model.pts 0) (D0.model.pts 1) = 16 := sq_to_val' dist_nonneg (by norm_num) (by rw [s01]; norm_num)
  have v12 : dist (D0.model.pts 1) (D0.model.pts 2) = 24 := sq_to_val' dist_nonneg (by norm_num) (by rw [s12]; norm_num)
  have v20 : dist (D0.model.pts 2) (D0.model.pts 0) = 32 := sq_to_val' dist_nonneg (by norm_num) (by rw [s20]; norm_num)
  have v10 : dist (D0.model.pts 1) (D0.model.pts 0) = 16 := by rw [dist_comm]; exact v01
  have v21 : dist (D0.model.pts 2) (D0.model.pts 1) = 24 := by rw [dist_comm]; exact v12
  have v02 : dist (D0.model.pts 0) (D0.model.pts 2) = 32 := by rw [dist_comm]; exact v20
  have hDm : ∀ k, D.model.pts k = D0.model.pts (k + 2) := fun k => rfl
  have d12 : dist (D.model.pts 1) (D.model.pts 2) = 16 := by rw [hDm, hDm, e1, e2]; exact v01
  have d02 : dist (D.model.pts 0) (D.model.pts 2) = 24 := by rw [hDm, hDm, e3, e2]; exact v21
  have d01 : dist (D.model.pts 0) (D.model.pts 1) = 32 := by rw [hDm, hDm, e3, e1]; exact v20
  -- target
  obtain ⟨t01, t12, t20⟩ := Erdos634.Tiling44Bridge.targetTri_sides
  have hT : D.target = Erdos634.Tiling44Bridge.targetTri := rfl
  have g01 : dist (D.target.pts 0) (D.target.pts 1) = 176 := by
    rw [hT]; exact sq_to_val' dist_nonneg (by norm_num) (by rw [t01]; norm_num)
  have g12 : dist (D.target.pts 1) (D.target.pts 2) = 128 := by
    rw [hT]; exact sq_to_val' dist_nonneg (by norm_num) (by rw [t12]; norm_num)
  have g20 : dist (D.target.pts 2) (D.target.pts 0) = 128 := by
    rw [hT]; exact sq_to_val' dist_nonneg (by norm_num) (by rw [t20]; norm_num)
  have tne : ∀ x y : Fin 3, x ≠ y → D.target.pts x ≠ D.target.pts y := fun x y h hh =>
    h (D.target.indep.injective hh)
  have mne : ∀ x y : Fin 3, x ≠ y → D.model.pts x ≠ D.model.pts y := fun x y h hh =>
    h (D.model.indep.injective hh)
  -- base angle = beta
  have cT := cos_corner' (D.target.pts 2) (D.target.pts 1) (D.target.pts 0) (tne 2 1 (by decide)) (tne 0 1 (by decide))
  rw [dist_comm (D.target.pts 2) (D.target.pts 1), g12, g01, g20] at cT
  have cTv : Real.cos (cornerAngle (D.target.pts 2) (D.target.pts 1) (D.target.pts 0)) = 11 / 16 := by linarith [cT]
  have cM := cos_corner' (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) (mne 2 1 (by decide)) (mne 0 1 (by decide))
  rw [dist_comm (D.model.pts 2) (D.model.pts 1), d12, d01, dist_comm (D.model.pts 2) (D.model.pts 0), d02] at cM
  have cMv : Real.cos (cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0)) = 11 / 16 := by
    linarith [cM]
  have hbase : cornerAngle (D.target.pts 2) (D.target.pts 1) (D.target.pts 0) = mA D 1 := by
    rw [show mA D 1 = cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) from rfl]
    apply Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
      ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    exact cTv.trans cMv.symm
  have hr : (1 / 8 : ℝ) ≠ 0 := by norm_num
  have hr0 : (0 : ℝ) < 1 / 8 := by norm_num
  refine ⟨scaleDissection 0 (1 / 8) hr D, ?_, ?_, ?_, ?_, ?_⟩
  · rw [scaleDissection_model_pts, scaleDissection_model_pts, Realizable.homothetyEquiv_apply, Realizable.homothetyEquiv_apply, dist_homothety, d12]; norm_num
  · rw [scaleDissection_model_pts, scaleDissection_model_pts, Realizable.homothetyEquiv_apply, Realizable.homothetyEquiv_apply, dist_homothety, d02]; norm_num
  · rw [scaleDissection_model_pts, scaleDissection_model_pts, Realizable.homothetyEquiv_apply, Realizable.homothetyEquiv_apply, dist_homothety, d01]; norm_num
  · rw [scaleDissection_target_pts, scaleDissection_target_pts, scaleDissection_target_pts, Realizable.homothetyEquiv_apply, Realizable.homothetyEquiv_apply, Realizable.homothetyEquiv_apply, dist_homothety, dist_homothety, g20, g12]
  · have e : ∀ x y z, cornerAngle (AffineMap.homothety (0 : Plane) (1 / 8 : ℝ) x) (AffineMap.homothety (0 : Plane) (1 / 8 : ℝ) y) (AffineMap.homothety (0 : Plane) (1 / 8 : ℝ) z) = cornerAngle x y z := by
      intro x y z
      have := Erdos634.Draft.ThmDRun.angle_homothety (0 : Plane) (1 / 8 : ℝ) hr hr0 x y z
      simpa [Realizable.homothetyEquiv_apply] using this
    show cornerAngle ((scaleDissection 0 (1 / 8) hr D).target.pts 2) ((scaleDissection 0 (1 / 8) hr D).target.pts 1) ((scaleDissection 0 (1 / 8) hr D).target.pts 0) =
      cornerAngle ((scaleDissection 0 (1 / 8) hr D).model.pts 2) ((scaleDissection 0 (1 / 8) hr D).model.pts 1) ((scaleDissection 0 (1 / 8) hr D).model.pts 0)
    simp only [scaleDissection_target_pts, scaleDissection_model_pts, Realizable.homothetyEquiv_apply]
    rw [e, e]
    exact hbase

end Erdos634.Draft.BRPFC

#print axioms Erdos634.Draft.BRPFC.lemma35_unc_applies_44
