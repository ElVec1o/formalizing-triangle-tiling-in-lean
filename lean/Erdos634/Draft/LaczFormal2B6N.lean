import Mathlib
import Erdos634.Draft.LaczFormal2B6M

/-!
# Witnesses for B6: the `30-60-90` rectangle `1 x sqrt 3` and the square, as instances of `lem38_rect` / `isosceles_rect`

NOTE, UNAUDITED.  `witness_30_60_90`: `rectC 1 (sqrt 3)` is a `CongruentRegionDissection` of `Rect 1 (sqrt 3)` whose model has angle `pi/2` at
vertex `1` and `pi/3` at vertex `0`; `L2B6H.lem38_rect` applies and yields its conclusion (so its hypotheses are satisfiable).
`witness_square`: `rectC 1 1` has angles `pi/4, pi/2` and `L2B6J.isosceles_rect` applies.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.TilePlacement Erdos634.RegionDissection Erdos634.Laczkovich.L1990N
  Erdos634.Laczkovich.L1990O Erdos634.Laczkovich.L2B6M

namespace Erdos634.Laczkovich.L2B6N

theorem cos_angle_coords (p q r : Plane) :
    Real.cos (EuclideanGeometry.angle p q r) =
      ((p 0 - q 0) * (r 0 - q 0) + (p 1 - q 1) * (r 1 - q 1)) /
        (Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) * Real.sqrt ((r 0 - q 0) ^ 2 + (r 1 - q 1) ^ 2)) := by
  unfold EuclideanGeometry.angle
  rw [InnerProductGeometry.cos_angle]
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sq_abs]
  ring_nf

theorem angle_eq_of_cos {p q r : Plane} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi)
    (h : Real.cos (EuclideanGeometry.angle p q r) = Real.cos θ) : EuclideanGeometry.angle p q r = θ :=
  Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩ ⟨h0, h1⟩ h

theorem witness_30_60_90 :
    ∃ (C : CongruentRegionDissection 2), C.region = Rect 1 (Real.sqrt 3) ∧
      angleAt C.model 1 = Real.pi / 2 ∧ angleAt C.model 0 = Real.pi / 3 := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h33 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨rectC 1 (Real.sqrt 3) one_pos h3, rectC_region _ _ _ _, ?_, ?_⟩
  · show angleAt (triA 1 (Real.sqrt 3) (mul_pos one_pos h3).ne') 1 = _
    have : angleAt (triA 1 (Real.sqrt 3) (mul_pos one_pos h3).ne') 1 =
        EuclideanGeometry.angle (mkPt 1 (Real.sqrt 3)) (mkPt 1 0) (mkPt 0 0) := by
      unfold angleAt cornerAngle
      simp [triA_pts]
    rw [this]
    apply angle_eq_of_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [cos_angle_coords, Real.cos_pi_div_two]
    simp
  · show angleAt (triA 1 (Real.sqrt 3) (mul_pos one_pos h3).ne') 0 = _
    have : angleAt (triA 1 (Real.sqrt 3) (mul_pos one_pos h3).ne') 0 =
        EuclideanGeometry.angle (mkPt 1 0) (mkPt 0 0) (mkPt 1 (Real.sqrt 3)) := by
      unfold angleAt cornerAngle
      simp [triA_pts]
    rw [this]
    apply angle_eq_of_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [cos_angle_coords, Real.cos_pi_div_three]
    simp
    rw [show (1 + 3 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem witness_square :
    ∃ (C : CongruentRegionDissection 2), C.region = Rect 1 1 ∧
      angleAt C.model 1 = Real.pi / 2 ∧ angleAt C.model 0 = Real.pi / 4 := by
  refine ⟨rectC 1 1 one_pos one_pos, rectC_region _ _ _ _, ?_, ?_⟩
  · show angleAt (triA 1 1 (mul_pos one_pos one_pos).ne') 1 = _
    have : angleAt (triA 1 1 (mul_pos one_pos one_pos).ne') 1 =
        EuclideanGeometry.angle (mkPt 1 1) (mkPt 1 0) (mkPt 0 0) := by
      unfold angleAt cornerAngle
      simp [triA_pts]
    rw [this]
    apply angle_eq_of_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [cos_angle_coords, Real.cos_pi_div_two]
    simp
  · show angleAt (triA 1 1 (mul_pos one_pos one_pos).ne') 0 = _
    have : angleAt (triA 1 1 (mul_pos one_pos one_pos).ne') 0 =
        EuclideanGeometry.angle (mkPt 1 0) (mkPt 0 0) (mkPt 1 1) := by
      unfold angleAt cornerAngle
      simp [triA_pts]
    rw [this]
    apply angle_eq_of_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [cos_angle_coords, Real.cos_pi_div_four]
    simp
    norm_num
    field_simp
    exact (Real.sq_sqrt (by norm_num)).symm

/-- the conclusion of `lem38_rect` is realised on the `30-60-90` witness. -/
theorem lem38_rect_witness :
    ∃ (C : CongruentRegionDissection 2) (a b : ℕ), 0 < a ∧ 0 < b ∧ C.region = Rect 1 (Real.sqrt 3) ∧
      ((1 = a * sideOpp C.model 0 ∧ Real.sqrt 3 = b * sideOpp C.model 2) ∨
       (1 = a * sideOpp C.model 2 ∧ Real.sqrt 3 = b * sideOpp C.model 0)) := by
  obtain ⟨C, hreg, h1, h0⟩ := witness_30_60_90
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨a, b, ha, hb, hab⟩ := Erdos634.Laczkovich.L2B6H.lem38_rect C one_pos h3 hreg h1 (Or.inl h0)
  exact ⟨C, a, b, ha, hb, hreg, hab⟩

/-- the conclusion of `isosceles_rect` on the square. -/
theorem isosceles_rect_witness : ∃ r : ℚ, (1 : ℝ) = r := by
  obtain ⟨C, hreg, h1, h0⟩ := witness_square
  exact Erdos634.Laczkovich.L2B6J.isosceles_rect C one_pos one_pos hreg h0 h1 1 (by simp)

end Erdos634.Laczkovich.L2B6N

#print axioms Erdos634.Laczkovich.L2B6N.lem38_rect_witness
#print axioms Erdos634.Laczkovich.L2B6N.isosceles_rect_witness
