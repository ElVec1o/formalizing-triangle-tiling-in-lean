import Mathlib
import Erdos634.Draft.B633NL3b
import Erdos634.Draft.ThmDScale

/-!
# B633NL13: Theorem 32 (3), tile clause, applied to a PAIR of DIFFERENT dissections of the 28-target class (re-audit 2026-10-26, residual of gap G2)

NOTE, UNAUDITED.  Credit: Beeson (the 28-tiling, `BeesonMap28a.t10_witness`), Beeson-Laczkovich-Zhang (Thm 32), Beeson-Rosu, Bonfioli, Paliy, Herdt.
`B633NL3b.thm32_three_tile_applied` had the pair `(D, D)`.  Here `D' = scaleDissection (D.target.pts 0) 2 D` is a second dissection of the SIMILAR triangle of twice the size
(distinct target: `dist D'.target.pts i D'.target.pts j = 2 * dist ...`, nonzero, so `D'.target != D.target`); same `N = 28`, tile twice the size.
HONEST LIMIT: there is exactly one dissection of the 28-target in the corpus up to homothety.  A dissection of the very SAME target with a DIFFERENT tile cannot exist (that is what
Thm 32 (3) says for this class: outside parts (1), (2) the tile is determined), and a different-size tile needs `Compose.compose` of the ladder with a scaled copy, not built here.
So the conclusion `Perm model model'` is still forced by the construction (homothety preserves angles); what is new is that the hypotheses of `thm32_three_tile` are discharged for two
genuinely different objects.
-/

open Real Erdos634.Geometry Erdos634.Realizable Erdos634.TilePlacement Erdos634.Draft.TheoremPConditional Erdos634.Draft.B633NL3

namespace Erdos634.Draft.B633NL13

theorem angleAt_scale {N : ℕ} (D : CongruentDissection N) (p : Plane) (k : Fin 3) :
    (scaleDissection p 2 two_ne_zero D).target.angleAt k = D.target.angleAt k ∧
    (scaleDissection p 2 two_ne_zero D).model.angleAt k = D.model.angleAt k := by
  constructor <;>
  · show cornerAngle _ _ _ = cornerAngle _ _ _
    simp only [scaleDissection_target_pts, scaleDissection_model_pts]
    exact Erdos634.Draft.ThmDRun.angle_homothety _ _ _ (by norm_num) _ _ _

theorem thm32_three_tile_pair : ∃ (D D' : CongruentDissection 28), D'.target ≠ D.target ∧
    (∀ i j : Fin 3, dist (D'.target.pts i) (D'.target.pts j) = 2 * dist (D.target.pts i) (D.target.pts j)) ∧
    [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2].Perm
      [D'.model.angleAt 0, D'.model.angleAt 1, D'.model.angleAt 2] := by
  obtain ⟨D, h1, h2, -, h3, h4⟩ := Erdos634.Draft.B633NL3b.thm32_three_witness
  set D' := scaleDissection (D.target.pts 0) 2 two_ne_zero D with hD'
  have hd : ∀ i j : Fin 3, dist (D'.target.pts i) (D'.target.pts j) = 2 * dist (D.target.pts i) (D.target.pts j) := by
    intro i j
    rw [hD', scaleDissection_target_pts, scaleDissection_target_pts, homothetyEquiv_dist, abs_of_pos (by norm_num)]
  have hang := fun k => angleAt_scale D (D.target.pts 0) k
  have hnr : ¬ [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm
      [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] := fun h => h2 (by
      obtain ⟨σ, hσ⟩ := Erdos634.Draft.BeesonOther633I.perm_equiv (a := D.target.angleAt) (b := D.model.angleAt) h
      exact Erdos634.Draft.W1L1.similar_of_angles D σ (fun k => (hσ k).symm))
  have hmod : [D'.model.angleAt 0, D'.model.angleAt 1, D'.model.angleAt 2] =
      [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] := by
    rw [(hang 0).2, (hang 1).2, (hang 2).2]
  have htar : [D'.target.angleAt 0, D'.target.angleAt 1, D'.target.angleAt 2] =
      [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] := by
    rw [(hang 0).1, (hang 1).1, (hang 2).1]
  refine ⟨D, D', ?_, hd, ?_⟩
  · intro h
    have h01 := hd 0 1
    rw [h] at h01
    have h0 : dist (D.target.pts 0) (D.target.pts 1) = 0 := by linarith
    have : D.target.pts 0 = D.target.pts 1 := dist_eq_zero.mp h0
    exact absurd (D.target.indep.injective this) (by decide)
  · exact thm32_three_tile D D' h1 (by rw [htar]) hnr (by rw [htar, hmod]; exact hnr) h3 h4
end Erdos634.Draft.B633NL13

#print axioms Erdos634.Draft.B633NL13.thm32_three_tile_pair
