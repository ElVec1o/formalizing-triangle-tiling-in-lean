import Erdos634.Draft.BeesonFan3L7
import Erdos634.CertCoord
import Erdos634.Draft.FluxGridWitness

/-!
# VertexFan 3, part 4: witness for `l7_side` (hypotheses satisfiable)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 7), Laczkovich, Beeson-Zhang.
The one-tile dissection of the obtuse triangle `(0,0), (4,0), (1,1)` (`gamma = mA D 2` at `(1,1)`, `c = 4`): `gamma > pi/2` and, for the side
`k = 1` (from `(4,0)` to `(1,1)`, length `sqrt 10 != 4`), no tile edge on the side has the length of `c`.  Only the HYPOTHESES are
witnessed on a real dissection (the conclusion is trivial for one tile).  A multi-tile obtuse witness is not in the corpus.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.BeesonMap22a Erdos634.SideWall

namespace Erdos634.BeesonFan3

theorem wit7_det : det3 0 0 4 0 1 1 ≠ 0 := by norm_num [det3]

noncomputable def wit7T : Tri := mkTri 0 0 4 0 1 1 wit7_det

noncomputable def wit7D : CongruentDissection 1 where
  target := wit7T
  tile := fun _ => wit7T
  covers := by
    show (⋃ _ : Fin 1, wit7T.carrier) = wit7T.carrier
    exact Set.iUnion_const _
  interiors_disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
  model := wit7T
  tiles_congruent := fun _ => Tri.Congruent.refl wit7T

theorem l7_side_witness :
    ∃ (D : CongruentDissection 1) (k : Fin 3), Real.pi / 2 < mA D 2 ∧
      ∀ i : Fin 1, ∀ j : Fin 3, wallFun D.target k ((D.tile i).pts j) = 0 →
        wallFun D.target k ((D.tile i).pts (j + 1)) = 0 →
        dist ((D.tile i).pts j) ((D.tile i).pts (j + 1)) ≠ dist (D.model.pts 0) (D.model.pts 1) := by
  have p0 : wit7T.pts 0 = mkPt 0 0 := rfl
  have p1 : wit7T.pts 1 = mkPt 4 0 := rfl
  have p2 : wit7T.pts 2 = mkPt 1 1 := rfl
  have d01 : dist (mkPt 0 0) (mkPt 4 0) = 4 :=
    Erdos634.Draft.FluxWitness.dist_of_sq' (by norm_num) (by rw [dist_sq_mkPt]; norm_num)
  have d02 : dist (mkPt 0 0) (mkPt 1 1) = Real.sqrt 2 :=
    Erdos634.Draft.FluxWitness.dist_of_sq' (Real.sqrt_nonneg 2) (by rw [dist_sq_mkPt]; norm_num)
  have d12 : dist (mkPt 4 0) (mkPt 1 1) = Real.sqrt 10 :=
    Erdos634.Draft.FluxWitness.dist_of_sq' (Real.sqrt_nonneg 10) (by rw [dist_sq_mkPt]; norm_num)
  have s2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have s10 := Real.sq_sqrt (show (0 : ℝ) ≤ 10 by norm_num)
  have s2p : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨wit7D, 1, ?_, ?_⟩
  · -- obtuse: law of cosines at the model vertex 2
    have hl := EuclideanGeometry.law_cos (wit7D.model.pts 0) (wit7D.model.pts 2) (wit7D.model.pts 1)
    show Real.pi / 2 < EuclideanGeometry.angle (wit7T.pts 0) (wit7T.pts 2) (wit7T.pts 1)
    change dist (wit7T.pts 0) (wit7T.pts 1) * dist (wit7T.pts 0) (wit7T.pts 1) =
      dist (wit7T.pts 0) (wit7T.pts 2) * dist (wit7T.pts 0) (wit7T.pts 2) +
        dist (wit7T.pts 1) (wit7T.pts 2) * dist (wit7T.pts 1) (wit7T.pts 2) -
        2 * dist (wit7T.pts 0) (wit7T.pts 2) * dist (wit7T.pts 1) (wit7T.pts 2) *
          Real.cos (EuclideanGeometry.angle (wit7T.pts 0) (wit7T.pts 2) (wit7T.pts 1)) at hl
    rw [dist_comm (wit7T.pts 1) (wit7T.pts 2), p0, p1, p2, d01, d02, dist_comm, d12] at hl
    by_contra hnot
    push Not at hnot
    have hc : 0 ≤ Real.cos (EuclideanGeometry.angle (wit7T.pts 0) (wit7T.pts 2) (wit7T.pts 1)) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [EuclideanGeometry.angle_nonneg (wit7T.pts 0) (wit7T.pts 2) (wit7T.pts 1), Real.pi_pos], hnot⟩
    rw [p0, p1, p2] at hc
    have hs10 : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith [mul_pos s2p hs10, mul_nonneg (mul_pos s2p hs10).le hc]
  · intro i j h0 h1
    have hbT : ∀ m : Fin 3, (wit7T.basis : Fin 3 → Plane) m = wit7T.pts m := fun m => rfl
    have hw0 : wallFun wit7T 1 (wit7T.pts 0) = -1 := by
      show -(wit7T.basis.coord (1 + 2)) (wit7T.pts 0) = -1
      have : (1 + 2 : Fin 3) = 0 := by decide
      rw [this, ← hbT, AffineBasis.coord_apply_eq]
    show dist (wit7T.pts j) (wit7T.pts (j + 1)) ≠ dist (wit7T.pts 0) (wit7T.pts 1)
    change wallFun wit7T 1 (wit7T.pts j) = 0 at h0
    change wallFun wit7T 1 (wit7T.pts (j + 1)) = 0 at h1
    fin_cases j
    · exfalso; simp at h0; rw [hw0] at h0; norm_num at h0
    · intro h
      simp only [Fin.mk_one, Fin.isValue] at h
      have e : dist (wit7T.pts 1) (wit7T.pts (1 + 1)) = Real.sqrt 10 := by
        have : (1 + 1 : Fin 3) = 2 := by decide
        rw [this, p1, p2, d12]
      rw [e, p0, p1, d01] at h
      nlinarith [s10]
    · exfalso
      have : ((2 : Fin 3) + 1) = 0 := by decide
      simp only [Fin.reduceFinMk, Fin.isValue] at h1
      rw [this, hw0] at h1; norm_num at h1

end Erdos634.BeesonFan3

#print axioms Erdos634.BeesonFan3.l7_side_witness
