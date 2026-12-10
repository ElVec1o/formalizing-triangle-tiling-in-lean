import Mathlib
import Erdos634.Draft.Wk32T710Print
import Erdos634.Draft.BeesonL88B
import Erdos634.Draft.BeesonT710H

/-!
# Wk34: a real witness for the hypotheses of `Wk32.t710_iv_only_if` (named gap W32-G3)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v9 Theorem 7.10 (iv), Fig. 5), Beeson-Rosu, Zhang, Laczkovich, Herdt, Paliy.
Formalization debt, not progress on the /goal outcomes.

`BeesonT710.thm710_iv 1 1 (sqrt 3) 1` is the tiling of `ISO(sqrt 3, 3)` (base angles `pi/6`, apex `2 pi/3`) by `N = 6` copies of the `(pi/3, pi/6, pi/2)` tile
`Hm(sqrt 3, 1)`.  This file derives the angle facts (law of cosines, exact cosines `sqrt 3/2`, `1/2`, `-1/2`) and exhibits:
`TileAngles D alpha beta (pi/2)`, `TgtAngles D beta beta (2 alpha)`, `not Equilateral D`, `N = 6 * 1^2`, hence every hypothesis of `t710_iv_only_if`
holds, and its conclusion (`beta = pi/6`, `alpha = pi/3`) is an instance of the theorem on a real tiling.
-/

namespace Erdos634.Wk34

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.BeesonT710 Erdos634.Draft.LaczFormal Erdos634.Draft.TheoremPConditional
  Erdos634.Draft.BeesonL88

theorem s3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
theorem s3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

theorem solve_c {s c : ℝ} (hs : s ^ 2 = 3) (h : s * c = 3 / 2) : c = s / 2 := by
  linear_combination (s / 3) * h - (c / 3) * hs

theorem model_dists3(P0 P1 P2 : Plane) (h0 : P0 = mkPt 0 0) (h1 : P1 = mkPt (Real.sqrt 3) 0) (h2 : P2 = mkPt 0 1) :
    dist P0 P1 = Real.sqrt 3 ∧ dist P0 P2 = 1 ∧ dist P1 P2 = 2 := by
  subst h0 h1 h2
  have hs := s3_sq
  refine ⟨?_, ?_, ?_⟩
  · refine dist_of_sq dist_nonneg s3_pos.le ?_
    rw [dist_sq_mkPt]; nlinarith
  · refine dist_of_sq dist_nonneg (by norm_num) ?_
    rw [dist_sq_mkPt]; norm_num
  · refine dist_of_sq dist_nonneg (by norm_num) ?_
    rw [dist_sq_mkPt]; nlinarith

theorem target_dists3 (T0 T1 T2 : Plane) (h0 : T0 = mkPt 0 (-3)) (h1 : T1 = mkPt (Real.sqrt 3) 0) (h2 : T2 = mkPt 0 3) :
    dist T0 T1 = 2 * Real.sqrt 3 ∧ dist T1 T2 = 2 * Real.sqrt 3 ∧ dist T0 T2 = 6 := by
  subst h0 h1 h2
  have hs := s3_sq
  refine ⟨?_, ?_, ?_⟩
  · refine dist_of_sq dist_nonneg (by linarith [s3_pos]) ?_
    rw [dist_sq_mkPt]; nlinarith
  · refine dist_of_sq dist_nonneg (by linarith [s3_pos]) ?_
    rw [dist_sq_mkPt]; nlinarith
  · refine dist_of_sq dist_nonneg (by norm_num) ?_
    rw [dist_sq_mkPt]; norm_num

set_option maxHeartbeats 1000000 in
/-- `ISO(sqrt 3, 3)` tiled by 6 copies of `Hm(sqrt 3, 1)`: the angle facts. -/
theorem witness_iv_angles :
    ∃ (D : CongruentDissection ((1 * 1 + (1 * 1 + 1 * 1)) + (1 * 1 + (1 * 1 + 1 * 1)))) (α β : ℝ),
      TileAngles D α β (Real.pi / 2) ∧ TgtAngles D β β (2 * α) ∧ ¬ Equilateral D := by
  have hs := s3_sq
  have s0 := s3_pos
  obtain ⟨hX, hY, D, hT, hM, -⟩ := thm710_iv 1 (by norm_num) (Real.sqrt 3) 1 s0 one_pos (by nlinarith)
  have m0 : D.model.pts 0 = mkPt 0 0 := by rw [hM]; simp [Hm, mkTri]
  have m1 : D.model.pts 1 = mkPt (Real.sqrt 3) 0 := by rw [hM]; simp [Hm, mkTri]
  have m2 : D.model.pts 2 = mkPt 0 1 := by rw [hM]; simp [Hm, mkTri]
  have t0 : D.target.pts 0 = mkPt 0 (-3) := by rw [hT]; simp [ISO, mkTri]
  have t1 : D.target.pts 1 = mkPt (Real.sqrt 3) 0 := by rw [hT]; simp [ISO, mkTri]
  have t2 : D.target.pts 2 = mkPt 0 3 := by rw [hT]; simp [ISO, mkTri]
  obtain ⟨d01, d02, d12⟩ := model_dists3 _ _ _ m0 m1 m2
  obtain ⟨e01, e12, e02⟩ := target_dists3 _ _ _ t0 t1 t2
  have d10 : dist (D.model.pts 1) (D.model.pts 0) = Real.sqrt 3 := by rw [dist_comm]; exact d01
  have d20 : dist (D.model.pts 2) (D.model.pts 0) = 1 := by rw [dist_comm]; exact d02
  have d21 : dist (D.model.pts 2) (D.model.pts 1) = 2 := by rw [dist_comm]; exact d12
  have f10 : dist (D.target.pts 1) (D.target.pts 0) = 2 * Real.sqrt 3 := by rw [dist_comm]; exact e01
  have f21 : dist (D.target.pts 2) (D.target.pts 1) = 2 * Real.sqrt 3 := by rw [dist_comm]; exact e12
  have f20 : dist (D.target.pts 2) (D.target.pts 0) = 6 := by rw [dist_comm]; exact e02
  have a11 : ((1 : Fin 3) + 1) = 2 := by decide
  have a12 : ((1 : Fin 3) + 2) = 0 := by decide
  have a21 : ((2 : Fin 3) + 1) = 0 := by decide
  have a22 : ((2 : Fin 3) + 2) = 1 := by decide
  have a01 : ((0 : Fin 3) + 1) = 1 := by decide
  have a02 : ((0 : Fin 3) + 2) = 2 := by decide
  have hρ : D.model.angleAt 0 = Real.pi / 2 := by
    have h : D.model.angleAt 0 = EuclideanGeometry.angle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) := by
      show EuclideanGeometry.angle (D.model.pts (0 + 1)) (D.model.pts 0) (D.model.pts (0 + 2)) = _
      rw [a01, a02]
    rw [h]
    have lc := EuclideanGeometry.law_cos (D.model.pts 1) (D.model.pts 0) (D.model.pts 2)
    rw [d12, d10, d20] at lc
    have hc : Real.cos (EuclideanGeometry.angle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2)) = 0 := by
      have : Real.sqrt 3 * 1 * Real.cos (EuclideanGeometry.angle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2)) = 0 := by
        nlinarith [lc, hs]
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (by positivity)
      · exact h
    exact angle_eq_of_cos (ang_bounds _ _ _).1 (ang_bounds _ _ _).2 (by positivity) (by linarith [Real.pi_pos])
      (by rw [hc, Real.cos_pi_div_two])
  have hα : D.model.angleAt 1 = EuclideanGeometry.angle (D.model.pts 0) (D.model.pts 1) (D.model.pts 2) := by
    show EuclideanGeometry.angle (D.model.pts (1 + 1)) (D.model.pts 1) (D.model.pts (1 + 2)) = _
    rw [a11, a12, EuclideanGeometry.angle_comm]
  have hβ : D.model.angleAt 2 = EuclideanGeometry.angle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) := by
    show EuclideanGeometry.angle (D.model.pts (2 + 1)) (D.model.pts 2) (D.model.pts (2 + 2)) = _
    rw [a21, a22]
  -- model angle 1 has cos sqrt3/2 (the pi/6 angle), model angle 2 has cos 1/2 (the pi/3 angle)
  have c1 : Real.cos (D.model.angleAt 1) = Real.sqrt 3 / 2 := by
    rw [hα]
    have lc := EuclideanGeometry.law_cos (D.model.pts 0) (D.model.pts 1) (D.model.pts 2)
    rw [d02, d01, d21] at lc
    exact solve_c hs (by linear_combination (1 / 4) * lc + (1 / 4) * hs)
  have c2 : Real.cos (D.model.angleAt 2) = 1 / 2 := by
    rw [hβ]
    have lc := EuclideanGeometry.law_cos (D.model.pts 0) (D.model.pts 2) (D.model.pts 1)
    rw [d01, d02, d12] at lc
    linear_combination (1 / 4) * lc - (1 / 4) * hs
  have hτ0 : D.target.angleAt 0 = EuclideanGeometry.angle (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) := by
    show EuclideanGeometry.angle (D.target.pts (0 + 1)) (D.target.pts 0) (D.target.pts (0 + 2)) = _
    rw [a01, a02]
  have hτ1 : D.target.angleAt 1 = EuclideanGeometry.angle (D.target.pts 2) (D.target.pts 1) (D.target.pts 0) := by
    show EuclideanGeometry.angle (D.target.pts (1 + 1)) (D.target.pts 1) (D.target.pts (1 + 2)) = _
    rw [a11, a12]
  have hτ2 : D.target.angleAt 2 = EuclideanGeometry.angle (D.target.pts 0) (D.target.pts 2) (D.target.pts 1) := by
    show EuclideanGeometry.angle (D.target.pts (2 + 1)) (D.target.pts 2) (D.target.pts (2 + 2)) = _
    rw [a21, a22]
  have cτ0 : Real.cos (D.target.angleAt 0) = Real.sqrt 3 / 2 := by
    rw [hτ0]
    have lc := EuclideanGeometry.law_cos (D.target.pts 1) (D.target.pts 0) (D.target.pts 2)
    rw [e12, f10, f20] at lc
    exact solve_c hs (by linear_combination (1 / 24) * lc)
  have cτ2 : Real.cos (D.target.angleAt 2) = Real.sqrt 3 / 2 := by
    rw [hτ2]
    have lc := EuclideanGeometry.law_cos (D.target.pts 0) (D.target.pts 2) (D.target.pts 1)
    rw [e01, e02, e12] at lc
    exact solve_c hs (by linear_combination (1 / 24) * lc)
  have cτ1 : Real.cos (D.target.angleAt 1) = -1 / 2 := by
    rw [hτ1]
    have lc := EuclideanGeometry.law_cos (D.target.pts 2) (D.target.pts 1) (D.target.pts 0)
    rw [f20, f21, e01] at lc
    generalize Real.cos (EuclideanGeometry.angle (D.target.pts 2) (D.target.pts 1) (D.target.pts 0)) = c at lc ⊢
    linear_combination (1 / 24) * lc + ((1 - c) / 3) * hs
  have c2α : Real.cos (2 * D.model.angleAt 2) = -1 / 2 := by
    rw [Real.cos_two_mul, c2]; norm_num
  have bd : ∀ (T : Erdos634.Geometry.Tri) (j : Fin 3), 0 ≤ T.angleAt j ∧ T.angleAt j ≤ Real.pi := fun T j => ang_bounds _ _ _
  have hsum := D.model.angleAt_sum
  have e0 : D.target.angleAt 0 = D.model.angleAt 1 :=
    angle_eq_of_cos (bd _ _).1 (bd _ _).2 (bd _ _).1 (bd _ _).2 (by rw [cτ0, c1])
  have e2 : D.target.angleAt 2 = D.model.angleAt 1 :=
    angle_eq_of_cos (bd _ _).1 (bd _ _).2 (bd _ _).1 (bd _ _).2 (by rw [cτ2, c1])
  have e1 : D.target.angleAt 1 = 2 * D.model.angleAt 2 := by
    refine angle_eq_of_cos (bd _ _).1 (bd _ _).2 (by linarith [(bd D.model 2).1]) ?_ (by rw [cτ1, c2α])
    linarith [(bd D.model 1).1, hρ]
  refine ⟨D, D.model.angleAt 2, D.model.angleAt 1, ?_, ?_, ?_⟩
  · -- alpha = model angle 2, beta = model angle 1, right angle model 0
    refine ⟨Equiv.swap 0 2, ?_, ?_, ?_⟩
    · show D.model.angleAt ((Equiv.swap (0 : Fin 3) 2) 0) = _
      rw [Equiv.swap_apply_left]
    · show D.model.angleAt ((Equiv.swap (0 : Fin 3) 2) 1) = _
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    · show D.model.angleAt ((Equiv.swap (0 : Fin 3) 2) 2) = _
      rw [Equiv.swap_apply_right]; exact hρ
  · have s12 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 ∧ (Equiv.swap (1 : Fin 3) 2) 1 = 2 ∧
        (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
    refine ⟨Equiv.swap 1 2, ?_, ?_, ?_⟩
    · rw [s12.1]; exact e0
    · rw [s12.2.1]; exact e2
    · rw [s12.2.2]; exact e1
  · intro hEq
    have h0 := hEq 0
    have := congrArg Real.cos h0
    rw [cτ0, Real.cos_pi_div_three] at this
    nlinarith [hs, s0]

theorem t710_iv_only_if_witness :
    ∃ (N : ℕ) (D : CongruentDissection N) (α β : ℝ), TileAngles D α β (Real.pi / 2) ∧ TgtAngles D β β (2 * α) ∧
      ¬ Equilateral D ∧ (∃ k : ℕ, N = 6 * k ^ 2) ∧ (β = Real.pi / 6 ∧ α = Real.pi / 3) := by
  obtain ⟨D, α, β, ht, hg, hne⟩ := witness_iv_angles
  have hk : ∃ k : ℕ, ((1 * 1 + (1 * 1 + 1 * 1)) + (1 * 1 + (1 * 1 + 1 * 1)) : ℕ) = 6 * k ^ 2 := ⟨1, by norm_num⟩
  exact ⟨_, D, α, β, ht, hg, hne, hk, Erdos634.Wk32.t710_iv_only_if D ht hg hne hk⟩

end Erdos634.Wk34

#print axioms Erdos634.Wk34.witness_iv_angles
#print axioms Erdos634.Wk34.t710_iv_only_if_witness
