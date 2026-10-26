import Mathlib
import Erdos634.Draft.BRPFW4S7Pos
import Erdos634.Draft.BRPFApex2
import Erdos634.Draft.BRPFApex1
import Erdos634.Draft.BRPFOwn4k
import Erdos634.Draft.BRPFOwn4h
import Erdos634.Draft.BRPFOwn4i
import Erdos634.Draft.BRPFOwn4j
import Erdos634.Draft.BRPFOwnWit6

/-!
# BRPFOwnWit9: real witnesses on `D44s` (the 44-tiling scaled by `1/8`, tile `(2,3,4)`, `(m,k) = (1,2)`) for the NON-contradiction lemmas of the own route

NOTE, UNAUDITED.  Credit: Beeson and Rosu (arXiv 2607.23453 v3, Lemmas 23, 30(D), 34, Theorem 37), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.  Formalization debt (non-vacuity of
lemma hypotheses; printed-route audit gap G2), not progress on the /goal outcomes.

`D44s` is a real `CongruentDissection` of the isosceles triangle `(16,16,22)` (the scale `j = 2` of `(k^3, k^3, m(3k^2 - m^2)) = (8,8,11)`) by the tile `(2,3,4) = (km, k^2 - m^2, k^2)`.  The lemmas below do
not use the target-side hypothesis `hT` (which fails at `j = 2`, see `BRPFOwnWit10.not_hT_44`), only the model sides (`hasSides_model8`) and local angle facts; each is instantiated so that
all its hypotheses hold and its conclusion is obtained: `hmodel_gen`, `model_angle_values2`, `alpha_edges` (+ a negative control: the conclusion is false at a non-alpha vertex),
`beta_edges`, `apex_tiles`, `unique_beta_tile`, `x_zero_base`, `x_zero_leg`, `corner_cards_eq`, `side_counts_printed`.
-/

open scoped Classical

namespace Erdos634.Draft.BRPFOwnWit9

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Tiling44Bridge Erdos634.Draft.FluxGridWitness
  Erdos634.Draft.BRPFW4 Erdos634.Draft.BRPFW4S7 Erdos634.Draft.BRPFW4S7P Erdos634.Draft.BRPFOwnWit6

noncomputable abbrev D := Erdos634.Draft.BRPFW4S7.D44s

theorem one_le : 1 ≤ 1 := le_refl 1
theorem one_lt_two : 1 < 2 := by norm_num

/-- `hmodel_gen` on the real 44-tiling -/
theorem w_hmodel_gen : ∀ (i : Fin Tiling44.tiles.length) (j : Fin 3),
    cornerAngle ((D.tile i).pts (j + 1)) ((D.tile i).pts j) ((D.tile i).pts (j + 2))
      ∈ ({alphaT 1 2, betaT 1 2, 2 * alphaT 1 2 + betaT 1 2} : Finset ℝ) :=
  hmodel_gen D 1 2 one_le one_lt_two hasSides_model8

/-- `model_angle_values2` on the real 44-tiling -/
theorem w_model_angle_values2 :
    ∃ τ : Equiv.Perm (Fin 3), dist (D.model.pts (τ 1)) (D.model.pts (τ 2)) = ((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) ∧
      dist (D.model.pts (τ 2)) (D.model.pts (τ 0)) = ((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2 ∧
      dist (D.model.pts (τ 0)) (D.model.pts (τ 1)) = ((2 : ℕ) : ℝ) ^ 2 ∧ D.model.angleAt (τ 0) = alphaT 1 2 ∧
      D.model.angleAt (τ 1) = betaT 1 2 ∧ D.model.angleAt (τ 2) = 2 * alphaT 1 2 + betaT 1 2 :=
  model_angle_values2 D 1 2 one_le one_lt_two hasSides_model8

/-- `alpha_edges`: tile 42 has `alpha` at the apex `U`; its two edges at `U` are `3` and `4` -/
theorem w_alpha_edges : ∃ (i : Fin Tiling44.tiles.length) (k0 m0 j0 : Fin 3), k0 ≠ m0 ∧ k0 ≠ j0 ∧ m0 ≠ j0 ∧
    (D.tile i).localAngle ((D.tile i).pts k0) = alphaT 1 2 ∧
    ((dist ((D.tile i).pts k0) ((D.tile i).pts m0) = ((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2 ∧
        dist ((D.tile i).pts k0) ((D.tile i).pts j0) = ((2 : ℕ) : ℝ) ^ 2) ∨
      (dist ((D.tile i).pts k0) ((D.tile i).pts m0) = ((2 : ℕ) : ℝ) ^ 2 ∧
        dist ((D.tile i).pts k0) ((D.tile i).pts j0) = ((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2)) := by
  obtain ⟨-, t, ⟨k0, m0, j0, hkm, hkj, hmj, hk, hm, hj⟩, hα⟩ := tile1B
  have hα' : (D.tile t).localAngle ((D.tile t).pts k0) = alphaT 1 2 := by rw [hk]; exact hα
  exact ⟨t, k0, m0, j0, hkm, hkj, hmj, hα', alpha_edges D 1 2 one_le one_lt_two hasSides_model8 t hkm hkj hmj hα'⟩

theorem dist_p0p1 : dist ((D.tile j42).pts 0) ((D.tile j42).pts 1) = 2 := by
  rw [u42_0, u42_1]
  exact dsq (x₁ := 33 / 4) (y₁ := 9 * s15 / 4) (x₂ := 41 / 4) (y₂ := 9 * s15 / 4) (by norm_num) (by norm_num)

/-- NEGATIVE CONTROL for `alpha_edges`: at the vertex `0` of tile 42 (not an `alpha` vertex) the conclusion is FALSE (the edge there has length `2`), so `alpha_edges` cannot hold
there, and the tile's angle at that vertex is not `alphaT 1 2` -/
theorem alpha_edges_neg_control : ¬ ((D.tile j42).localAngle ((D.tile j42).pts 0) = alphaT 1 2) := by
  intro h
  have := alpha_edges D 1 2 one_le one_lt_two hasSides_model8 j42 (k0 := 0) (m0 := 1) (j0 := 2) (by decide) (by decide) (by decide) h
  rw [dist_p0p1] at this
  norm_num at this


theorem angle_dists_beta (P0 P1 P2 : Plane) (h12 : dist P1 P2 = 3) (h10 : dist P1 P0 = 2) (h20 : dist P2 P0 = 4) :
    cornerAngle P1 P0 P2 = betaT 1 2 := by
  have h := EuclideanGeometry.law_cos P1 P0 P2
  rw [h12, h10, h20] at h
  have hc : Real.cos (cornerAngle P1 P0 P2) = 11 / 16 := by unfold cornerAngle; nlinarith
  rw [betaT_eq]
  exact Real.injOn_cos (cornerAngle_mem _ _ _) β44_mem (hc.trans cos_β44.symm)

theorem beta42 : (D.tile j42).localAngle ((D.tile j42).pts 0) = betaT 1 2 := by
  rw [Tri.localAngle_vertex]
  show cornerAngle ((D.tile j42).pts (0 + 1)) ((D.tile j42).pts 0) ((D.tile j42).pts (0 + 2)) = _
  have e1 : (0 : Fin 3) + 1 = 1 := rfl
  have e2 : (0 : Fin 3) + 2 = 2 := rfl
  rw [e1, e2, u42_0, u42_1, u42_2]
  apply angle_dists_beta
  · unfold UB; rw [dist_mk, show ((41 / 4 : ℝ) - 11) ^ 2 + (9 * s15 / 4 - 3 * s15) ^ 2 = 3 ^ 2 by have := s15_sq; nlinarith]
    exact Real.sqrt_sq (by norm_num)
  · rw [dist_mk, show ((41 / 4 : ℝ) - 33 / 4) ^ 2 + (9 * s15 / 4 - 9 * s15 / 4) ^ 2 = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · unfold UB; rw [dist_mk, show ((11 : ℝ) - 33 / 4) ^ 2 + (3 * s15 - 9 * s15 / 4) ^ 2 = 4 ^ 2 by have := s15_sq; nlinarith]
    exact Real.sqrt_sq (by norm_num)

/-- `beta_edges` on the real 44-tiling: tile 42 has `beta` at its vertex `0`; its edges there are `m k = 2` and `k^2 = 4` -/
theorem w_beta_edges :
    (dist ((D.tile j42).pts 0) ((D.tile j42).pts 1) = ((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) ∧
        dist ((D.tile j42).pts 0) ((D.tile j42).pts 2) = ((2 : ℕ) : ℝ) ^ 2) ∨
    (dist ((D.tile j42).pts 0) ((D.tile j42).pts 1) = ((2 : ℕ) : ℝ) ^ 2 ∧
        dist ((D.tile j42).pts 0) ((D.tile j42).pts 2) = ((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) :=
  beta_edges D 1 2 one_le one_lt_two hasSides_model8 j42 (k0 := 0) (m0 := 1) (j0 := 2) (by decide) (by decide) (by decide) beta42

/-- `apex_tiles` on the real 44-tiling: the apex (target angle `3 alpha`) carries exactly three `alpha` tiles -/
theorem w_apex_tiles : ∃ t1 t2 t3 : Fin Tiling44.tiles.length, t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3 ∧
    (D.tile t1).localAngle (D.target.pts 2) = alphaT 1 2 ∧ (D.tile t2).localAngle (D.target.pts 2) = alphaT 1 2 ∧
    (D.tile t3).localAngle (D.target.pts 2) = alphaT 1 2 ∧
    ∀ i, i ≠ t1 → i ≠ t2 → i ≠ t3 → (D.tile i).localAngle (D.target.pts 2) = 0 :=
  apex_tiles D 1 2 one_le one_lt_two hasSides_model8 2 (by rw [target_angleAt8, t_angle2, alphaT_eq])

theorem target_angle0_beta : D.target.angleAt 0 = betaT 1 2 := by rw [target_angleAt8, t_angle0, betaT_eq]

theorem no_alpha_corner0 : ∀ i, (D.tile i).localAngle (D.target.pts 0) ≠ alphaT 1 2 := fun i => by
  rw [alphaT_eq]; exact no_alpha_corner44 0 (by rw [target_angleAt8, t_angle0]) i

/-- `unique_beta_tile` on the real 44-tiling at the base corner `0` (a `beta` corner with no `alpha` tile) -/
theorem w_unique_beta_tile : ∀ t t' : Fin Tiling44.tiles.length, (D.tile t).localAngle (D.target.pts 0) = betaT 1 2 →
    (D.tile t').localAngle (D.target.pts 0) = betaT 1 2 → t = t' :=
  unique_beta_tile D 1 2 one_le one_lt_two hasSides_model8 target_angle0_beta no_alpha_corner0

/-- `x_zero_base`: the base `m(3k^2 - m^2) = 11` is `0*2 + 1*3 + 2*4` with `z = 2 >= k` and `x = 0` -/
theorem w_x_zero_base : (0 : ℕ) = 0 :=
  x_zero_base 2 1 one_le one_lt_two (by norm_num) 0 1 2 (by norm_num) (le_refl 2)

/-- `x_zero_leg`: the leg `k^3 = 8` is `0*2 + 0*3 + 2*4` with `z = 2 >= k` and `x = 0` -/
theorem w_x_zero_leg : (0 : ℕ) = 0 :=
  x_zero_leg 2 1 one_le one_lt_two 0 0 2 (by norm_num) (le_refl 2)

theorem gamma_lt_pi : gammaT 1 2 < Real.pi := by
  rw [gammaT_eq]; linarith [alpha_pos, beta44_pos']

/-- `corner_cards_eq` at the apex of the real 44-tiling -/
theorem w_corner_cards : ∃ p q r : ℕ, (p : ℝ) * α44 + (q : ℝ) * β44 + (r : ℝ) * (2 * α44 + β44) = D.target.angleAt 2 := by
  obtain ⟨p, q, r, h, -⟩ := corner_cards_eq D (γ := 2 * α44 + β44) rfl alpha_pos beta44_pos' three_α_two_β α44_irr hmodel44
    (k := 2) ((target_angle_lt_gamma8 2).trans gamma_lt_pi)
  exact ⟨p, q, r, h⟩

theorem dist_apex_base : dist (D.target.pts 2) (D.target.pts 0) = 16 := by
  rw [D44s_target2, D44s_target0]
  exact dsq (x₁ := 11) (y₁ := 3 * s15) (x₂ := 0) (y₂ := 0) (by norm_num) (by have := s15_sq; nlinarith)

theorem dir_apex_base : (1 / dist (D.target.pts 2) (D.target.pts 0)) • (D.target.pts 0 - D.target.pts 2) = Erdos634.Draft.BRPFW4S7.eB := by
  rw [dist_apex_base, D44s_target2, D44s_target0]
  apply s7_ext <;> simp [Erdos634.Draft.BRPFW4S7.eB, mkPt] <;> ring

theorem endV_base : L34EndW D 2 1 (D.target.pts 0) ((1 / dist (D.target.pts 0) (D.target.pts 2)) • (D.target.pts 2 - D.target.pts 0)) := by
  intro i₀ E W hV hd hE hα
  exact absurd hα (by rw [alphaT_eq]; exact no_alpha_corner44 0 (by rw [target_angleAt8, t_angle0]) i₀)

/-- `side_counts_printed` on the real 44-tiling for the side from the apex `U` to the base corner `(0,0)` (length `16`): `k = 2 <= z` and `2 x + 3 y + 4 z = 16` -/
theorem w_side_counts : ∃ x y z : ℕ, 2 ≤ z ∧ (x : ℝ) * 2 + (y : ℝ) * 3 + (z : ℝ) * 4 = 16 := by
  have hEu : L34EndW D 2 1 (D.target.pts 2) ((1 / dist (D.target.pts 2) (D.target.pts 0)) • (D.target.pts 0 - D.target.pts 2)) := by
    rw [dir_apex_base, D44s_target2]; exact endW44
  obtain ⟨x, y, z, h, hz, -⟩ := side_counts_printed 2 1 one_le one_lt_two (by norm_num) D hasSides_model8 hnoG8
    (u := 2) (v := 0) (w := 1) (by decide) (by decide) (by decide) hEu endV_base
  refine ⟨x, y, z, hz, ?_⟩
  rw [dist_apex_base] at h
  norm_num at h
  linarith

end Erdos634.Draft.BRPFOwnWit9
