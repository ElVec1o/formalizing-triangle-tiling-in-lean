import Mathlib
import Erdos634.Draft.BeesonL88A

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i) / BM-L75: a real witness (p, r) = (1, 2), N = 10 -- chunk B: angles and `IrrPi alpha`

NOTE, UNAUDITED.  2026-10-24.  Credit: Michael Beeson (1206.1974 v7 Lemma 7.5, Theorem 7.8, Theorem 7.10), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`witness_angles`: there is a real `CongruentDissection N10` (from `BeesonT710.thm710_ii_if 1 2`) and angles `alpha, beta` with tile angles `(alpha, beta, pi/2)`,
target angles `(beta, beta, 2 alpha)` and `alpha` an irrational multiple of `pi`; plus the exact cosines `cos alpha = sqrt5/5`.
-/

namespace Erdos634.Draft.BeesonL88

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.BeesonT710 Erdos634.Draft.LaczFormal Erdos634.Draft.TheoremPConditional
  Erdos634.EdgeWordConversion

theorem cos_a {s c : ℝ} (hs : s ^ 2 = 5) (lc : 2 * 2 = 1 * 1 + s * s - 2 * 1 * s * c) : c = s / 5 := by
  have h : s * c = 1 := by linear_combination (1/2) * lc + (1/2) * hs
  linear_combination (1/5) * ((-c) * hs + s * h)

theorem cos_b {s c : ℝ} (hs : s ^ 2 = 5) (lc : 1 * 1 = 2 * 2 + s * s - 2 * 2 * s * c) : c = 2 * s / 5 := by
  have h : s * c = 2 := by linear_combination (1/4) * lc + (1/4) * hs
  linear_combination (1/5) * ((-c) * hs + s * h)

theorem cos_t {s c : ℝ} (hs : s ^ 2 = 5) (lc : 5 * 5 = 5 * 5 + 4 * s * (4 * s) - 2 * 5 * (4 * s) * c) :
    c = 2 * s / 5 := by
  have h : s * c = 2 := by linear_combination (1/40) * lc + (2/5) * hs
  linear_combination (1/5) * ((-c) * hs + s * h)

theorem cos_t' {s c : ℝ} (hs : s ^ 2 = 5) (lc : 5 * 5 = 4 * s * (4 * s) + 5 * 5 - 2 * (4 * s) * 5 * c) :
    c = 2 * s / 5 := by
  have h : s * c = 2 := by linear_combination (1/40) * lc + (2/5) * hs
  linear_combination (1/5) * ((-c) * hs + s * h)

theorem witness_angles :
    ∃ (D : CongruentDissection N10) (α β : ℝ), TileAngles D α β (Real.pi / 2) ∧ TgtAngles D β β (2 * α) ∧ IrrPi α := by
  obtain ⟨X, Y, hX, hY, D, hXe, hYe, -, hT, hx, hy, hM⟩ := thm710_ii_if 1 2 (by norm_num) (by norm_num)
  have hXs : X = Real.sqrt 5 := by rw [hXe]; norm_num
  have hYs : Y = 2 * Real.sqrt 5 := by rw [hYe]; norm_num
  subst hXs hYs
  have hs := s5_sq
  have s0 := s5_pos
  have m0 : D.model.pts 0 = mkPt 0 0 := by rw [hM]; simp [Hm, mkTri]
  have m1 : D.model.pts 1 = mkPt 1 0 := by rw [hM]; simp [Hm, mkTri]
  have m2 : D.model.pts 2 = mkPt 0 2 := by rw [hM]; simp [Hm, mkTri]
  have t0 : D.target.pts 0 = mkPt 0 (-(2 * Real.sqrt 5)) := by rw [hT]; simp [ISO, mkTri]
  have t1 : D.target.pts 1 = mkPt (Real.sqrt 5) 0 := by rw [hT]; simp [ISO, mkTri]
  have t2 : D.target.pts 2 = mkPt 0 (2 * Real.sqrt 5) := by rw [hT]; simp [ISO, mkTri]
  obtain ⟨d01, d02, d12⟩ := model_dists _ _ _ m0 m1 m2
  obtain ⟨e01, e12, e02⟩ := target_dists _ _ _ t0 t1 t2
  have d10 : dist (D.model.pts 1) (D.model.pts 0) = 1 := by rw [dist_comm]; exact d01
  have d20 : dist (D.model.pts 2) (D.model.pts 0) = 2 := by rw [dist_comm]; exact d02
  have d21 : dist (D.model.pts 2) (D.model.pts 1) = Real.sqrt 5 := by rw [dist_comm]; exact d12
  have f10 : dist (D.target.pts 1) (D.target.pts 0) = 5 := by rw [dist_comm]; exact e01
  have f21 : dist (D.target.pts 2) (D.target.pts 1) = 5 := by rw [dist_comm]; exact e12
  have f20 : dist (D.target.pts 2) (D.target.pts 0) = 4 * Real.sqrt 5 := by rw [dist_comm]; exact e02
  have a11 : ((1 : Fin 3) + 1) = 2 := by decide
  have a12 : ((1 : Fin 3) + 2) = 0 := by decide
  have a21 : ((2 : Fin 3) + 1) = 0 := by decide
  have a22 : ((2 : Fin 3) + 2) = 1 := by decide
  have a01 : ((0 : Fin 3) + 1) = 1 := by decide
  have a02 : ((0 : Fin 3) + 2) = 2 := by decide
  -- model angles
  have hρ : D.model.angleAt 0 = Real.pi / 2 := by
    have h : D.model.angleAt 0 = EuclideanGeometry.angle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) := by
      show EuclideanGeometry.angle (D.model.pts (0 + 1)) (D.model.pts 0) (D.model.pts (0 + 2)) = _
      rw [a01, a02]
    rw [h]
    have lc := EuclideanGeometry.law_cos (D.model.pts 1) (D.model.pts 0) (D.model.pts 2)
    rw [d12, d10, d20] at lc
    have hc : Real.cos (EuclideanGeometry.angle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2)) = 0 := by
      linear_combination (1/4) * lc - (1/4) * hs
    exact angle_eq_of_cos (ang_bounds _ _ _).1 (ang_bounds _ _ _).2 (by positivity) (by linarith [Real.pi_pos])
      (by rw [hc, Real.cos_pi_div_two])
  have hα : D.model.angleAt 1 = EuclideanGeometry.angle (D.model.pts 0) (D.model.pts 1) (D.model.pts 2) := by
    show EuclideanGeometry.angle (D.model.pts (1 + 1)) (D.model.pts 1) (D.model.pts (1 + 2)) = _
    rw [a11, a12, EuclideanGeometry.angle_comm]
  have hβ : D.model.angleAt 2 = EuclideanGeometry.angle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) := by
    show EuclideanGeometry.angle (D.model.pts (2 + 1)) (D.model.pts 2) (D.model.pts (2 + 2)) = _
    rw [a21, a22]
  have cα : Real.cos (D.model.angleAt 1) = Real.sqrt 5 / 5 := by
    rw [hα]
    have lc := EuclideanGeometry.law_cos (D.model.pts 0) (D.model.pts 1) (D.model.pts 2)
    rw [d02, d01, d21] at lc
    exact cos_a hs lc
  have cβ : Real.cos (D.model.angleAt 2) = 2 * Real.sqrt 5 / 5 := by
    rw [hβ]
    have lc := EuclideanGeometry.law_cos (D.model.pts 0) (D.model.pts 2) (D.model.pts 1)
    rw [d01, d02, d12] at lc
    exact cos_b hs lc
  -- target angles
  have hτ0 : D.target.angleAt 0 = EuclideanGeometry.angle (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) := by
    show EuclideanGeometry.angle (D.target.pts (0 + 1)) (D.target.pts 0) (D.target.pts (0 + 2)) = _
    rw [a01, a02]
  have hτ1 : D.target.angleAt 1 = EuclideanGeometry.angle (D.target.pts 2) (D.target.pts 1) (D.target.pts 0) := by
    show EuclideanGeometry.angle (D.target.pts (1 + 1)) (D.target.pts 1) (D.target.pts (1 + 2)) = _
    rw [a11, a12]
  have hτ2 : D.target.angleAt 2 = EuclideanGeometry.angle (D.target.pts 0) (D.target.pts 2) (D.target.pts 1) := by
    show EuclideanGeometry.angle (D.target.pts (2 + 1)) (D.target.pts 2) (D.target.pts (2 + 2)) = _
    rw [a21, a22]
  have cτ0 : Real.cos (D.target.angleAt 0) = 2 * Real.sqrt 5 / 5 := by
    rw [hτ0]
    have lc := EuclideanGeometry.law_cos (D.target.pts 1) (D.target.pts 0) (D.target.pts 2)
    rw [e12, f10, f20] at lc
    exact cos_t hs lc
  have cτ2 : Real.cos (D.target.angleAt 2) = 2 * Real.sqrt 5 / 5 := by
    rw [hτ2]
    have lc := EuclideanGeometry.law_cos (D.target.pts 0) (D.target.pts 2) (D.target.pts 1)
    rw [e01, e02, e12] at lc
    exact cos_t' hs lc
  have cτ1 : Real.cos (D.target.angleAt 1) = -3 / 5 := by
    rw [hτ1]
    have lc := EuclideanGeometry.law_cos (D.target.pts 2) (D.target.pts 1) (D.target.pts 0)
    rw [f20, f21, e01] at lc
    linear_combination (1/50) * lc - (8/25) * hs
  have c2α : Real.cos (2 * D.model.angleAt 1) = -3 / 5 := by
    rw [Real.cos_two_mul, cα, div_pow, hs]; norm_num
  have bd : ∀ (T : Erdos634.Geometry.Tri) (j : Fin 3), 0 ≤ T.angleAt j ∧ T.angleAt j ≤ Real.pi := fun T j => ang_bounds _ _ _
  have hsum := D.model.angleAt_sum
  have e0 : D.target.angleAt 0 = D.model.angleAt 2 :=
    angle_eq_of_cos (bd _ _).1 (bd _ _).2 (bd _ _).1 (bd _ _).2 (by rw [cτ0, cβ])
  have e2 : D.target.angleAt 2 = D.model.angleAt 2 :=
    angle_eq_of_cos (bd _ _).1 (bd _ _).2 (bd _ _).1 (bd _ _).2 (by rw [cτ2, cβ])
  have e1 : D.target.angleAt 1 = 2 * D.model.angleAt 1 := by
    refine angle_eq_of_cos (bd _ _).1 (bd _ _).2 (by linarith [(bd D.model 1).1]) ?_ (by rw [cτ1, c2α])
    linarith [(bd D.model 2).1, hρ]
  refine ⟨D, D.model.angleAt 1, D.model.angleAt 2, ?_, ?_, ?_⟩
  · refine ⟨Equiv.addRight 1, ?_, ?_, ?_⟩
    · show D.model.angleAt (0 + 1) = _
      rw [a01]
    · show D.model.angleAt (1 + 1) = _
      rw [a11]
    · show D.model.angleAt (2 + 1) = _
      rw [a21]; exact hρ
  · have s12 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 ∧ (Equiv.swap (1 : Fin 3) 2) 1 = 2 ∧
        (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
    refine ⟨Equiv.swap 1 2, ?_, ?_, ?_⟩
    · rw [s12.1]; exact e0
    · rw [s12.2.1]; exact e2
    · rw [s12.2.2]; exact e1
  · rintro ⟨q, hq⟩
    have h := niven (θ := 2 * D.model.angleAt 1) ⟨2 * q, by push_cast; rw [hq]; ring⟩ ⟨-3 / 5, by rw [c2α]; norm_num⟩
    rw [c2α] at h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h | h | h | h <;> norm_num at h

#print axioms witness_angles

end Erdos634.Draft.BeesonL88
