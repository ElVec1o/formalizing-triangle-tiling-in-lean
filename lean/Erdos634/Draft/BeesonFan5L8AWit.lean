import Erdos634.Draft.BeesonFan5L8A
import Erdos634.Draft.BeesonFan3L7Wit

/-!
# VertexFan 5, part 9: hypotheses of `l8_factA` are satisfiable

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 8), Laczkovich, Beeson-Rosu, Zhang, Paliy.

On the one-tile obtuse dissection `wit7D` of `(0,0), (4,0), (1,1)` (`gamma = mA D 2` at `(1,1)`, `c = 4` on the side `k = 0`):
`gamma > pi/2`, the single tile's edge on side `0` is the unique `c` edge on that side, and no tile has its `gamma` angle at either
end of the side.  Only the HYPOTHESES are witnessed (the conclusion is degenerate for one tile: `W = A`, `Ea = C`).  A multi-tile
obtuse witness with a vertex of the side strictly inside it is not in the corpus.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.BeesonMap22a Erdos634.SideWall Erdos634.BeesonFan3

namespace Erdos634.BeesonFan5

theorem wit7_gamma : Real.pi / 2 < mA wit7D 2 := by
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

theorem l8_factA_witness :
    ∃ (D : CongruentDissection 1) (k : Fin 3), Real.pi / 2 < mA D 2 ∧ ∃ (i₁ : Fin 1) (j₁ : Fin 3),
      wallFun D.target k ((D.tile i₁).pts j₁) = 0 ∧ wallFun D.target k ((D.tile i₁).pts (j₁ + 1)) = 0 ∧
      (∀ i : Fin 1, ∀ j : Fin 3, wallFun D.target k ((D.tile i).pts j) = 0 →
        wallFun D.target k ((D.tile i).pts (j + 1)) = 0 →
        dist ((D.tile i).pts j) ((D.tile i).pts (j + 1)) = dist (D.model.pts 0) (D.model.pts 1) → i = i₁ ∧ j = j₁) ∧
      (∀ i : Fin 1, (D.tile i).localAngle (D.target.pts k) ≠ mA D 2) ∧
      (∀ i : Fin 1, (D.tile i).localAngle (D.target.pts (k + 1)) ≠ mA D 2) := by
  have hγ := wit7_gamma
  have hs := cornerAngle_sum wit7T
  have hm : mA wit7D 2 = cornerAngle (wit7T.pts 0) (wit7T.pts 2) (wit7T.pts 1) := rfl
  have n0 : 0 ≤ cornerAngle (wit7T.pts 1) (wit7T.pts 0) (wit7T.pts 2) := EuclideanGeometry.angle_nonneg _ _ _
  have n1 : 0 ≤ cornerAngle (wit7T.pts 2) (wit7T.pts 1) (wit7T.pts 0) := EuclideanGeometry.angle_nonneg _ _ _
  refine ⟨wit7D, 0, hγ, 0, 0, ?_, ?_, ?_, ?_, ?_⟩
  · show wallFun wit7T 0 (wit7T.pts 0) = 0
    exact wallFun_eq_zero wit7T 0 (left_mem_segment ℝ _ _)
  · show wallFun wit7T 0 (wit7T.pts (0 + 1)) = 0
    exact wallFun_eq_zero wit7T 0 (right_mem_segment ℝ _ _)
  · intro i j h0 h1 _
    refine ⟨Subsingleton.elim i 0, ?_⟩
    change wallFun wit7T 0 (wit7T.pts j) = 0 at h0
    change wallFun wit7T 0 (wit7T.pts (j + 1)) = 0 at h1
    have hw2 : wallFun wit7T 0 (wit7T.pts 2) < 0 := by
      rcases side_vertices wit7T 0 2 with h | h | h
      · exact absurd (wit7T.indep.injective h) (by decide)
      · exact absurd (wit7T.indep.injective h) (by decide)
      · exact h
    fin_cases j
    · rfl
    · exfalso
      have : (1 + 1 : Fin 3) = 2 := by decide
      simp only [Fin.mk_one, Fin.isValue] at h1
      rw [this] at h1; linarith
    · exfalso
      simp only [Fin.reduceFinMk, Fin.isValue] at h0
      linarith
  · intro i h
    change wit7T.localAngle (wit7T.pts 0) = mA wit7D 2 at h
    rw [Tri.localAngle_vertex, hm] at h
    have e0 : cornerAngle (wit7T.pts (0 + 1)) (wit7T.pts 0) (wit7T.pts (0 + 2)) =
        cornerAngle (wit7T.pts 1) (wit7T.pts 0) (wit7T.pts 2) := rfl
    rw [e0] at h
    linarith
  · intro i h
    change wit7T.localAngle (wit7T.pts (0 + 1)) = mA wit7D 2 at h
    rw [Tri.localAngle_vertex, hm] at h
    have e1 : cornerAngle (wit7T.pts (0 + 1 + 1)) (wit7T.pts (0 + 1)) (wit7T.pts (0 + 1 + 2)) =
        cornerAngle (wit7T.pts 2) (wit7T.pts 1) (wit7T.pts 0) := rfl
    rw [e1] at h
    linarith

end Erdos634.BeesonFan5

#print axioms Erdos634.BeesonFan5.l8_factA_witness
