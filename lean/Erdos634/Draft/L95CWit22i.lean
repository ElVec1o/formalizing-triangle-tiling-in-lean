import Erdos634.Draft.LaczFormalTrapChart2

/-!
# L95C Wit22i: a witness for Laczkovich Lemma 2.2(i) (Stage A-fix1, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Lemma 2.2(i)), Beeson, Beeson-Zhang, Zhang.
`lemma22_i` applied to the tile `(2, 3, 4)` (`R234`, `cos` at vertex 0 `= 7/8`), the vectors `w = (1, 0)`, `d = (7/8, sqrt 15 / 8)` (norms `1`, `1`, angle
`arccos (7/8)` = the tile angle at vertex 0), `p = q = 1`: every hypothesis is discharged and the parallelogram `parSet 0 w d 1 1` is a rational similar dissection by the tile.
-/

open Erdos634 Erdos634.Geometry Erdos634.CertCoord Erdos634.LaczL22 Erdos634.LaczL24 Erdos634.LaczL35 Erdos634.LaczL37
  Erdos634.LaczTrapChart EuclideanGeometry

namespace Erdos634.L95C

theorem l95c_lemma22_i_instance :
    RatSimDiss R234.Δ (parSet (0 : Plane) (mkPt 1 0) (mkPt (7 / 8) (Real.sqrt 15 / 8)) 1 1) := by
  have h15 : Real.sqrt 15 * Real.sqrt 15 = 15 := Real.mul_self_sqrt (by norm_num)
  have hwn : ‖mkPt 1 0‖ = ((1 : ℚ) : ℝ) := norm_mkPt_of _ _ _ (by norm_num) (by norm_num)
  have hdn : ‖mkPt (7 / 8) (Real.sqrt 15 / 8)‖ = ((1 : ℚ) : ℝ) :=
    norm_mkPt_of _ _ _ (by norm_num) (by push_cast; nlinarith)
  have hang : InnerProductGeometry.angle (mkPt 1 0) (mkPt (7 / 8) (Real.sqrt 15 / 8))
      = cornerAngle (R234.Δ.pts 1) (R234.Δ.pts 0) (R234.Δ.pts 2) := by
    apply angle_eq_of_cos (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _)
      (angle_nonneg _ _ _) (angle_le_pi _ _ _)
    rw [InnerProductGeometry.cos_angle]
    have hc : Real.cos (vang R234.Δ 0) = 7 / 8 := by
      have := RTri.cos_vang0 R234
      rw [this]; simp [R234]; norm_num
    show _ = Real.cos (vang R234.Δ 0)
    rw [hc, hwn, hdn, inner_mkPt]
    push_cast
    nlinarith
  simpa using lemma22_i R234 0 _ _ 1 1 (by norm_num) (by norm_num) hwn hdn hang 1 1 (by norm_num) (by norm_num)

end Erdos634.L95C
#print axioms Erdos634.L95C.l95c_lemma22_i_instance
