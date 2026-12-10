import Erdos634.Draft.Wk58P

/-!
# Wk58P2: `angles_M0`: the model tile has the angles `(alpha, beta, gamma)` at the vertices `0, 1, 2` (DCG 48 (2012), Theorem 2.1 (v) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 335); see `Wk58P`.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.CertCoord Erdos634.Draft.Wk36 Erdos634.TilePlacement

namespace Erdos634.Draft.Wk58

namespace FanData
variable {k : ℕ} (F : FanData k)

theorem angles_M0 {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : F.d = γ) (hsum : α + β + γ = Real.pi)
    (hq : F.q = Real.sin α / Real.sin β) :
    angleAt F.M0 0 = α ∧ angleAt F.M0 1 = β ∧ angleAt F.M0 2 = γ := by
  have hw := F.w0_eq hα hβ hγ hsum hq
  have hsb : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith [F.hd0, hγ])
  have hsg : 0 < Real.sin γ := by rw [← hγ]; exact Real.sin_pos_of_pos_of_lt_pi F.hd0 F.hd1
  have hαpi : α < Real.pi := by linarith [F.hd0, hγ]
  have hc : 0 < Real.sin β / Real.sin γ := div_pos hsb hsg
  have a0 : angleAt F.M0 0 = α := by
    have e : angleAt F.M0 0 = EuclideanGeometry.angle (F.M0.pts 1) (F.M0.pts 0) (F.M0.pts 2) := rfl
    rw [e]
    unfold EuclideanGeometry.angle
    rw [F.M0_pts1, F.M0_pts0, F.M0_pts2]
    simp only [vsub_eq_sub, add_sub_cancel_left]
    rw [hw, InnerProductGeometry.angle_smul_right_of_pos _ _ hc]
    exact angle_rot F.u0_ne hα hαpi
  have a2 : angleAt F.M0 2 = γ := by
    have e : angleAt F.M0 2 = EuclideanGeometry.angle (F.M0.pts 0) (F.M0.pts 2) (F.M0.pts 1) := rfl
    rw [e]
    unfold EuclideanGeometry.angle
    rw [F.M0_pts1, F.M0_pts0, F.M0_pts2]
    simp only [vsub_eq_sub]
    have e1 : F.Z 0 - (F.Z 0 + F.w0) = -F.w0 := by abel
    have e2 : F.Z 0 + F.u0 - (F.Z 0 + F.w0) = -(F.q • rot (Real.cos F.d) (Real.sin F.d) F.w0) := by
      rw [F.SP]; abel
    rw [e1, e2, InnerProductGeometry.angle_neg_neg, InnerProductGeometry.angle_smul_right_of_pos _ _ F.hq]
    rw [angle_rot F.w0_ne F.hd0 F.hd1]
    exact hγ
  have hsumT := cornerAngle_sum F.M0
  have a1 : angleAt F.M0 1 = β := by
    have e1 : angleAt F.M0 1 = cornerAngle (F.M0.pts 2) (F.M0.pts 1) (F.M0.pts 0) := rfl
    have e0 : angleAt F.M0 0 = cornerAngle (F.M0.pts 1) (F.M0.pts 0) (F.M0.pts 2) := rfl
    have e2 : angleAt F.M0 2 = cornerAngle (F.M0.pts 0) (F.M0.pts 2) (F.M0.pts 1) := rfl
    rw [e0] at a0
    rw [e2] at a2
    rw [e1]
    linarith
  exact ⟨a0, a1, a2⟩

end FanData

end Erdos634.Draft.Wk58

#print axioms Erdos634.Draft.Wk58.FanData.angles_M0
