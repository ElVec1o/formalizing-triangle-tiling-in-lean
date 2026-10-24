import Erdos634.Draft.BeesonFan2L74
import Erdos634.Draft.FluxGridWitness

/-!
# VertexFan 2, part 4: witness for `l74_real` (hypotheses satisfiable on a real dissection)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Lemma 7.4), Laczkovich, Beeson-Zhang.
The 4-tile midpoint subdivision (`Subdivision.ladderDissection`, `k = 2`) of the right isosceles triangle with legs `sqrt 2`, hypotenuse 2,
tile `A=(0,0), B=(1/2,1/2), C=(1,0)` (legs `sqrt 2 / 2`, hypotenuse 1): `lam = sqrt 2`, `a = b = sqrt 2 / 2`, `c = 1`, `N = 4`.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.EdgeWordConversion Erdos634.Subdivision

namespace Erdos634.BeesonFan2

theorem wit_det : det3 0 0 (1 / 2) (1 / 2) 1 0 ≠ 0 := by norm_num [det3]

noncomputable def witTri : Tri := mkTri 0 0 (1 / 2) (1 / 2) 1 0 wit_det

noncomputable def witD : CongruentDissection (2 * 2) :=
  ⟨ladderDissection (witTri.pts 0) (witTri.pts 1) (witTri.pts 2) witTri.indep 2 (by norm_num), witTri,
    fun n => (ladderDissection_congruent _ _ _ witTri.indep 2 (by norm_num) n).symm⟩

theorem l74_ladder_witness :
    ∃ (D : CongruentDissection (2 * 2)) (lam : ℝ), Irrational lam ∧ 2 * lam ^ 2 = ((2 * 2 : ℕ) : ℝ) ∧ sideLen D 2 = 1 ∧
      dist (D.target.pts 0) (D.target.pts (0 + 1)) = lam ∧
      dist (D.target.pts 2) (D.target.pts (2 + 1)) = 2 * sideLen D 0 * lam := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  refine ⟨witD, Real.sqrt 2, irrational_sqrt_two, by push_cast; linarith, ?_, ?_, ?_⟩
  · show dist (mkPt 1 0) (mkPt 0 0) = 1
    exact Erdos634.Draft.FluxWitness.dist_of_sq' (by norm_num) (by
      rw [dist_sq_mkPt]; norm_num)
  · have hP : P (mkPt 0 0) (mkPt (1 / 2) (1 / 2)) (mkPt 1 0) 2 0 = mkPt 1 1 := by
      ext i; fin_cases i <;> simp [P] <;> norm_num
    show dist (mkPt 0 0) (P (mkPt 0 0) (mkPt (1 / 2) (1 / 2)) (mkPt 1 0) 2 0) = Real.sqrt 2
    rw [hP]
    exact Erdos634.Draft.FluxWitness.dist_of_sq' hs0 (by
      rw [dist_sq_mkPt]; norm_num)
  · have hP : P (mkPt 0 0) (mkPt (1 / 2) (1 / 2)) (mkPt 1 0) 0 2 = mkPt 2 0 := by
      ext i; fin_cases i <;> simp [P] <;> norm_num
    have ha : sideLen witD 0 = Real.sqrt 2 / 2 :=
      Erdos634.Draft.FluxWitness.dist_of_sq' (by positivity) (by
        show dist (mkPt 0 0) (mkPt (1 / 2) (1 / 2)) ^ 2 = _
        rw [dist_sq_mkPt]; nlinarith)
    rw [ha]
    show dist (P (mkPt 0 0) (mkPt (1 / 2) (1 / 2)) (mkPt 1 0) 0 2) (mkPt 0 0) = _
    rw [hP]
    have : dist (mkPt 2 0) (mkPt 0 0) = 2 :=
      Erdos634.Draft.FluxWitness.dist_of_sq' (by norm_num) (by rw [dist_sq_mkPt]; norm_num)
    rw [this]
    nlinarith

end Erdos634.BeesonFan2

#print axioms Erdos634.BeesonFan2.l74_ladder_witness
