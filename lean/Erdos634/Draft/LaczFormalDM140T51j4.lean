-- Draft/LaczFormalDM140T51j4.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.4: a WITNESS for `thm54_similar`.
--   The equilateral triangle `EqT` (vertices (0,0), (6,0), (3, 3 sqrt 3), the target of `Equilateral3`) with the one-piece dissection `oneTile EqT : SimRD 1`
--   (every hypothesis of `thm54_similar` is satisfied: region = carrier, all angles pi/3); the conclusion holds (angle pi/3).  One piece only; a multi-piece SimRD
--   witness (e.g. the 3-piece (30,30,120) centroid split of `Equilateral3`, or 9 equilateral tiles) is not built here because `Equilateral3.exists_dissection_3_model`
--   does not record its target.
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140T51i5
import Erdos634.Draft.LaczFormalDM140T51h6
import Erdos634.Draft.G3CAng
import Erdos634.Draft.SumTwoSquares
import Erdos634.Draft.LayerE1Tools

open scoped Classical
open Erdos634.Draft.SumTwoSquares

namespace Erdos634.Draft.LaczFormal.T51j4

noncomputable def rt : ℝ := Real.sqrt 3

theorem rt_sq : rt ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem rt_pos : 0 < rt := Real.sqrt_pos.mpr (by norm_num)

theorem hdet : Erdos634.CertCoord.det3 0 0 6 0 3 (3 * rt) ≠ 0 := by
  have := rt_pos
  unfold Erdos634.CertCoord.det3; nlinarith

noncomputable def EqT : Erdos634.Geometry.Tri := Erdos634.CertCoord.mkTri 0 0 6 0 3 (3 * rt) hdet

theorem eq_oppLen (j : Fin 3) : EqT.oppLen j = 6 := by
  have h := rt_sq
  obtain ⟨o0, o1, o2⟩ := Erdos634.Draft.LayerE1.oppLen_eq EqT
  have p : EqT.pts = ![Erdos634.CertCoord.mkPt 0 0, Erdos634.CertCoord.mkPt 6 0, Erdos634.CertCoord.mkPt 3 (3 * rt)] := Erdos634.CertCoord.mkTri_pts _ _ _ _ _ _ _
  fin_cases j
  · show EqT.oppLen 0 = 6
    rw [o0, p]; simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    exact dsq _ _ _ _ _ (by norm_num) (by nlinarith)
  · show EqT.oppLen 1 = 6
    rw [o1, p]; simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    exact dsq _ _ _ _ _ (by norm_num) (by nlinarith)
  · show EqT.oppLen 2 = 6
    rw [o2, p]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
    exact dsq _ _ _ _ _ (by norm_num) (by nlinarith)

theorem eq_angle (k : Fin 3) : EqT.angleAt k = Real.pi / 3 := by
  have hc := Erdos634.Draft.G3CAng.cos_angleAt_opp EqT k (by rw [eq_oppLen]; norm_num) (by rw [eq_oppLen]; norm_num)
  rw [eq_oppLen, eq_oppLen, eq_oppLen] at hc
  have h0 : 0 ≤ EqT.angleAt k := EuclideanGeometry.angle_nonneg _ _ _
  have h1 : EqT.angleAt k ≤ Real.pi := EuclideanGeometry.angle_le_pi _ _ _
  refine Real.injOn_cos ⟨h0, h1⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ ?_
  rw [hc, Real.cos_pi_div_three]; norm_num

/-- Non-vacuity of `thm54_similar`: the one-piece dissection of the equilateral triangle `EqT`. -/
theorem thm54_witness :
    ∃ l : Fin 3, (Erdos634.Draft.LaczFormal.T51h6.oneTile EqT).model.angleAt l = Real.pi / 3 ∨
      (Erdos634.Draft.LaczFormal.T51h6.oneTile EqT).model.angleAt l = 2 * Real.pi / 3 :=
  Erdos634.Draft.LaczFormal.T51i5.thm54_similar (Erdos634.Draft.LaczFormal.T51h6.oneTile EqT) EqT rfl eq_angle

end Erdos634.Draft.LaczFormal.T51j4

#print axioms Erdos634.Draft.LaczFormal.T51j4.thm54_witness
