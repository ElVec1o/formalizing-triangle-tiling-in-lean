import Mathlib
import Erdos634.Draft.LaczFormal3xxB0
import Erdos634.Draft.LaczFormal2B6N
import Erdos634.Draft.LaczFormalThm21Area

/-!
# Cell angles and the isometry `Rect |u| |w| -> pgramSet O u w` (for the "if" parts of DCG48 Thm 3.6 / Cor 3.7)

NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012), Thm 3.6), Beeson-Zhang.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.TilePlacement Erdos634.RegionDissection Erdos634.Laczkovich.L1990N
  Erdos634.Laczkovich.L1990O Erdos634.Laczkovich.L2B6M Erdos634.Laczkovich.L3xxB0 Erdos634.Laczkovich.L2B6N

namespace Erdos634.Laczkovich.L3xxB1

/-- the linear map `z |-> (z0/W) u + (z1/H) w`. -/
noncomputable def isoLin (u w : Plane) (W H : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun z := (z 0 / W) • u + (z 1 / H) • w
  map_add' x y := by
    simp only [PiLp.add_apply, add_div, add_smul]; abel
  map_smul' c x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
    congr 1 <;> congr 1 <;> ring

theorem isoLin_norm (u w : Plane) (hu : u ≠ 0) (hw : w ≠ 0) (hperp : u 0 * w 0 + u 1 * w 1 = 0) (z : Plane) :
    ‖isoLin u w ‖u‖ ‖w‖ z‖ = ‖z‖ := by
  have hW : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hH : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hu2 : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]; simp [Fin.sum_univ_two, sq_abs]
  have hw2 : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]; simp [Fin.sum_univ_two, sq_abs]
  rw [EuclideanSpace.norm_eq (isoLin u w ‖u‖ ‖w‖ z), EuclideanSpace.norm_eq z]
  congr 1
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, isoLin, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  field_simp
  linear_combination (2 * z 0 * z 1 * ‖w‖ * ‖u‖) * hperp - (z 0 ^ 2 * ‖w‖ ^ 2) * hu2 - (z 1 ^ 2 * ‖u‖ ^ 2) * hw2

noncomputable def isoLI (u w : Plane) (hu : u ≠ 0) (hw : w ≠ 0) (hperp : u 0 * w 0 + u 1 * w 1 = 0) :
    Plane ≃ₗᵢ[ℝ] Plane :=
  (LinearIsometry.mk (isoLin u w ‖u‖ ‖w‖) (isoLin_norm u w hu hw hperp)).toLinearIsometryEquiv rfl

noncomputable def isoAff (O u w : Plane) (hu : u ≠ 0) (hw : w ≠ 0) (hperp : u 0 * w 0 + u 1 * w 1 = 0) :
    Plane ≃ᵃⁱ[ℝ] Plane :=
  (isoLI u w hu hw hperp).toAffineIsometryEquiv.trans (shift O)

theorem isoAff_image (O u w : Plane) (hu : u ≠ 0) (hw : w ≠ 0) (hperp : u 0 * w 0 + u 1 * w 1 = 0) :
    (isoAff O u w hu hw hperp) '' Rect ‖u‖ ‖w‖ = Erdos634.Draft.LaczFormal.Thm21.pgramSet O u w := by
  have hW : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hH : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have happ : ∀ p : Plane, isoAff O u w hu hw hperp p = O + ((p 0 / ‖u‖) • u + (p 1 / ‖w‖) • w) := fun p => rfl
  ext z
  constructor
  · rintro ⟨p, ⟨h0, h1, h2, h3⟩, rfl⟩
    refine ⟨p 0 / ‖u‖, ⟨by positivity, by rw [div_le_one hW]; exact h1⟩, p 1 / ‖w‖,
      ⟨by positivity, by rw [div_le_one hH]; exact h3⟩, ?_⟩
    rw [happ, add_assoc]
  · rintro ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨mkPt (s * ‖u‖) (t * ‖w‖), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [mkPt]; positivity
    · simp [mkPt]; nlinarith
    · simp [mkPt]; positivity
    · simp [mkPt]; nlinarith
    · rw [happ, add_assoc]
      simp [mkPt]
      field_simp

/-- angles of the cell triangle `triA a b` when `b cos x = a sin x`. -/
theorem cell_angles (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx0 : 0 < x) (hx1 : x < Real.pi / 2)
    (hrel : b * Real.cos x = a * Real.sin x) :
    angleAt (triA a b (mul_pos ha hb).ne') 0 = x ∧ angleAt (triA a b (mul_pos ha hb).ne') 1 = Real.pi / 2 ∧
      angleAt (triA a b (mul_pos ha hb).ne') 2 = Real.pi / 2 - x := by
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hx1⟩
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
  have hb' : b = a / Real.cos x * Real.sin x := by field_simp; linarith
  have hsq : Real.sqrt (a ^ 2 + b ^ 2) = a / Real.cos x := by
    rw [show a ^ 2 + b ^ 2 = (a / Real.cos x) ^ 2 by
      rw [hb']; field_simp; nlinarith [Real.sin_sq_add_cos_sq x]]
    exact Real.sqrt_sq (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · have : angleAt (triA a b (mul_pos ha hb).ne') 0 =
        EuclideanGeometry.angle (mkPt a 0) (mkPt 0 0) (mkPt a b) := by
      unfold angleAt cornerAngle; simp [triA_pts]
    rw [this]
    apply angle_eq_of_cos hx0.le (by linarith [Real.pi_pos])
    rw [cos_angle_coords]
    simp [mkPt]
    rw [Real.sqrt_sq ha.le, hsq]
    field_simp
  · have : angleAt (triA a b (mul_pos ha hb).ne') 1 =
        EuclideanGeometry.angle (mkPt a b) (mkPt a 0) (mkPt 0 0) := by
      unfold angleAt cornerAngle; simp [triA_pts]
    rw [this]
    apply angle_eq_of_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [cos_angle_coords, Real.cos_pi_div_two]
    simp [mkPt]
  · have : angleAt (triA a b (mul_pos ha hb).ne') 2 =
        EuclideanGeometry.angle (mkPt 0 0) (mkPt a b) (mkPt a 0) := by
      unfold angleAt cornerAngle; simp [triA_pts]
    rw [this]
    apply angle_eq_of_cos (by linarith) (by linarith [Real.pi_pos])
    rw [cos_angle_coords, Real.cos_pi_div_two_sub]
    simp [mkPt]
    rw [Real.sqrt_sq hb.le, hsq]
    field_simp
    first | linear_combination b * hrel | linear_combination (-b) * hrel | linear_combination (-1) * hrel | linear_combination hrel

end Erdos634.Laczkovich.L3xxB1
