import Erdos634.Draft.BeesonFan10L35
import Erdos634.Tiling44Bridge

/-!
# FAN10 audit witness: the hypotheses of `lemma35_geom` (Beeson-Rosu Lemma 35) hold on a real dissection

NOTE, UNAUDITED.  Credit: Beeson-Rosu (2607.23453 v3, Lemma 35), Beeson, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.
The kernel-checked 44-tiling (`Tiling44Bridge.dissection`) of the isosceles triangle with sides `(176, 128, 128)` (apex `pts 2`, base corners `pts 0, pts 1`) by
the tile `(16, 24, 32)` (model relabelled so `a = |12| = 16 < b = |02| = 24 < c = |01| = 32`) satisfies every hypothesis of `lemma35_geom` with the REAL
parameters `k = 4 sqrt 2`, `m = 2 sqrt 2`, `j = sqrt 2 / 2` (so `km = 16`, `k^2 - m^2 = 24`, `k^2 = 32`, `N = 44 = j^2 (3k^2 - m^2)`), base angle `beta`.
Conclusion: `X = j k^3 = 128`, `Y = j m (3k^2 - m^2) = 176`.  (Printed Lemma 35 is stated with integers `k, m, j`; the algebra holds for reals, here `j = 2` in
the scaled integer picture `(k, m) = (2, 1)` with lambda = 8.)  So `lemma35_geom` is NOT vacuous.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Draft.BeesonFan10

noncomputable section

namespace Erdos634.Draft.BeesonFan10

theorem sq_to_val' {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x ^ 2 = c ^ 2) : x = c := by
  nlinarith [sq_nonneg (x - c), sq_nonneg (x + c)]

set_option maxHeartbeats 1600000 in
theorem lemma35_applies_on_44 :
    ∃ D : CongruentDissection Tiling44.tiles.length,
      dist (D.target.pts 1) (D.target.pts 2) = (Real.sqrt 2 / 2) * (4 * Real.sqrt 2) * (4 * Real.sqrt 2) ^ 2 ∧
      dist (D.target.pts 0) (D.target.pts 1) = (Real.sqrt 2 / 2) * (2 * Real.sqrt 2) *
        (((4 * Real.sqrt 2) ^ 2 - (2 * Real.sqrt 2) ^ 2) + 2 * (4 * Real.sqrt 2) ^ 2) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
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
  have h6 : ((Tiling44.tiles.length : ℕ) : ℝ) =
      (Real.sqrt 2 / 2) ^ 2 * (3 * (4 * Real.sqrt 2) ^ 2 - (2 * Real.sqrt 2) ^ 2) := by
    have hl : Tiling44.tiles.length = 44 := by decide
    rw [hl]; push_cast
    nlinarith [h2]
  have hk : (4 * Real.sqrt 2) * (2 * Real.sqrt 2) = 16 := by nlinarith [h2]
  have hk2 : (4 * Real.sqrt 2) ^ 2 = 32 := by nlinarith [h2]
  have hm2 : (2 * Real.sqrt 2) ^ 2 = 8 := by nlinarith [h2]
  refine ⟨D, ?_⟩
  have := lemma35_geom D (k := 4 * Real.sqrt 2) (m := 2 * Real.sqrt 2) (j := Real.sqrt 2 / 2)
    (by positivity) (by nlinarith) (by positivity) (by rw [d12, hk]) (by rw [d02, hk2, hm2]; norm_num)
    (by rw [d01, hk2]) (by rw [g20, g12]) hbase h6
  exact ⟨this.1, this.2.1⟩

#print axioms lemma35_applies_on_44

end Erdos634.Draft.BeesonFan10
