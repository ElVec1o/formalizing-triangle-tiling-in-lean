import Mathlib
import Erdos634.Draft.LaczFormalDM140T51f9
import Erdos634.Draft.LaczFormalDM140T51g
import Erdos634.Draft.LaczFormal1990Z

/-!
# Laczkovich, Discrete Math. 140 (1995) Thm 5.1: similarity normalisation of the target (part h1: geometry)

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DM 140 (1995) Thm 5.1), Beeson-Zhang.

* `lcot_angle`: cotangent of the angle between two plane vectors in coordinates.
* `simRD`: a similarity (any affine equivalence preserving all corner angles) carries a `SimRD` to a `SimRD` (same model).
* `norm_sim`: for any triangle `T` a similarity `e` (rotation or reflection, homothety, translation) with `e T` having vertices
  `(0,0)`, `(1,0)`, `(x,y)`, `y > 0`.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.RG Erdos634.TilePlacement Erdos634.CertCoord
open Erdos634.Laczkovich.L1990Z
open Erdos634.Laczkovich.L1990A (lcot)

namespace Erdos634.Draft.LaczFormal.T51h1

variable {N : ℕ}

theorem angleAt_sum3 (T : Tri) : T.angleAt 0 + T.angleAt 1 + T.angleAt 2 = Real.pi :=
  cornerAngle_sum T

theorem angleAt_lt_pi (T : Tri) (j : Fin 3) : T.angleAt j < Real.pi := by
  have h := angleAt_sum3 T
  have p0 := Erdos634.Geometry.Tri.angleAt_pos'' T 0
  have p1 := Erdos634.Geometry.Tri.angleAt_pos'' T 1
  have p2 := Erdos634.Geometry.Tri.angleAt_pos'' T 2
  fin_cases j <;> simp <;> linarith

theorem inner_plane (a b : Plane) : inner ℝ a b = a 0 * b 0 + a 1 * b 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- cotangent of the angle between two nonzero plane vectors with nonzero cross product. -/
theorem lcot_angle (a b : Plane) (ha : a ≠ 0) (hb : b ≠ 0) (hc : a 0 * b 1 - a 1 * b 0 ≠ 0) :
    lcot (InnerProductGeometry.angle a b) = (a 0 * b 0 + a 1 * b 1) / |a 0 * b 1 - a 1 * b 0| := by
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have h1 := InnerProductGeometry.cos_angle_mul_norm_mul_norm a b
  have h2 := InnerProductGeometry.sin_angle_mul_norm_mul_norm a b
  have e1 : inner ℝ a a = a 0 * a 0 + a 1 * a 1 := inner_plane a a
  have e2 : inner ℝ b b = b 0 * b 0 + b 1 * b 1 := inner_plane b b
  have e3 : inner ℝ a b = a 0 * b 0 + a 1 * b 1 := inner_plane a b
  have hsq : inner ℝ a a * inner ℝ b b - inner ℝ a b * inner ℝ a b = (a 0 * b 1 - a 1 * b 0) ^ 2 := by
    rw [e1, e2, e3]; ring
  rw [hsq, Real.sqrt_sq_eq_abs] at h2
  rw [e3] at h1
  have hpos : 0 < |a 0 * b 1 - a 1 * b 0| := abs_pos.mpr hc
  have hn : 0 < ‖a‖ * ‖b‖ := mul_pos hna hnb
  have hsin : Real.sin (InnerProductGeometry.angle a b) ≠ 0 := by
    intro h
    rw [h, zero_mul] at h2
    exact hpos.ne h2
  unfold lcot
  rw [div_eq_div_iff hsin hpos.ne']
  calc Real.cos (InnerProductGeometry.angle a b) * |a 0 * b 1 - a 1 * b 0|
      = Real.cos (InnerProductGeometry.angle a b) * (Real.sin (InnerProductGeometry.angle a b) * (‖a‖ * ‖b‖)) := by
        rw [h2]
    _ = (Real.cos (InnerProductGeometry.angle a b) * (‖a‖ * ‖b‖)) * Real.sin (InnerProductGeometry.angle a b) := by ring
    _ = _ := by rw [h1]

/-- A similarity preserving corner angles carries a `SimRD` to a `SimRD` with the same model. -/
noncomputable def simRD (D : SimRD N) (e : Plane ≃ᵃ[ℝ] Plane)
    (he : ∀ (T : Tri) (k : Fin 3), (mapTriA e T).angleAt k = T.angleAt k) : SimRD N where
  toRegionDissection := mapRA e D.toRegionDissection
  model := D.model
  angles_match := fun i => by
    obtain ⟨σ, hσ⟩ := D.angles_match i
    exact ⟨σ, fun v => by
      show D.model.angleAt (σ v) = (mapTriA e (D.tile i)).angleAt v
      rw [he, hσ v]⟩

theorem simRD_region (D : SimRD N) (e : Plane ≃ᵃ[ℝ] Plane) (he) :
    (simRD D e he).region = e '' D.region := rfl

theorem simRD_model (D : SimRD N) (e : Plane ≃ᵃ[ℝ] Plane) (he) : (simRD D e he).model = D.model := rfl

theorem sim_coords (u p0 z : Plane) (hu : u ≠ 0) (ε : ℝ) (hε : ε ^ 2 = 1) :
    simE (PhiIso u hu ε hε) (1 / ‖u‖) (by have := norm_pos_iff.mpr hu; positivity)
      (-((1 / ‖u‖) • PhiIso u hu ε hε p0)) z =
    mkPt ((u 0 * (z 0 - p0 0) + u 1 * (z 1 - p0 1)) / ‖u‖ ^ 2)
      (ε * (u 0 * (z 1 - p0 1) - u 1 * (z 0 - p0 0)) / ‖u‖ ^ 2) := by
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hne : ‖u‖ ≠ 0 := hnu.ne'
  rw [simE_apply]
  ext i
  fin_cases i
  · simp [PhiIso_apply, mkPt_zero]
    field_simp
    ring
  · simp [PhiIso_apply, mkPt_one]
    field_simp
    ring

/-- The coordinates of the image of `T` under the normalising similarity. -/
theorem norm_sim (T : Tri) :
    ∃ (A : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) (hc : 0 < c) (v : Plane),
      (mapTriA (simE A c hc.ne' v) T).pts 0 = mkPt 0 0 ∧ (mapTriA (simE A c hc.ne' v) T).pts 1 = mkPt 1 0 ∧
      0 < (mapTriA (simE A c hc.ne' v) T).pts 2 1 := by
  have hdet := T.det_ne_zero
  obtain ⟨u, hudef⟩ : ∃ u : Plane, u = T.pts 1 - T.pts 0 := ⟨_, rfl⟩
  have hu0 : u 0 = T.pts 1 0 - T.pts 0 0 := by rw [hudef]; simp
  have hu1 : u 1 = T.pts 1 1 - T.pts 0 1 := by rw [hudef]; simp
  have hdet' : u 0 * (T.pts 2 1 - T.pts 0 1) - u 1 * (T.pts 2 0 - T.pts 0 0) ≠ 0 := by
    rw [hu0, hu1]; unfold Tri.det at hdet; simpa using hdet
  have hu : u ≠ 0 := by
    intro h; apply hdet'; rw [h]; simp
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hne : ‖u‖ ≠ 0 := hnu.ne'
  have hu2 : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := norm_sq_plane' u
  obtain ⟨ε, hε, hεd⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧ 0 < ε * (u 0 * (T.pts 2 1 - T.pts 0 1) - u 1 * (T.pts 2 0 - T.pts 0 0)) := by
    rcases lt_or_gt_of_ne hdet' with h | h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  have hc : 0 < (1 / ‖u‖) := by positivity
  refine ⟨PhiIso u hu ε hε, 1 / ‖u‖, hc, -((1 / ‖u‖) • PhiIso u hu ε hε (T.pts 0)), ?_, ?_, ?_⟩
  · rw [mapTriA_pts, sim_coords]
    ext i; fin_cases i <;> simp [mkPt_zero, mkPt_one]
  · rw [mapTriA_pts, sim_coords, ← hu0, ← hu1]
    refine congrArg₂ mkPt ?_ ?_
    · rw [div_eq_one_iff_eq (pow_ne_zero 2 hne), hu2]; ring
    · have : u 0 * u 1 - u 1 * u 0 = 0 := by ring
      rw [this]; simp
  · rw [mapTriA_pts, sim_coords, mkPt_one]
    positivity

end Erdos634.Draft.LaczFormal.T51h1
