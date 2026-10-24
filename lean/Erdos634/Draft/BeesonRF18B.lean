import Erdos634.Draft.ZhangRat10Wit107

/-!
# Beeson 1206.1974 v7, Theorem 10.7 in the printed labelling-free form, with a witness

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Thm 10.7), Beeson-Zhang, Zhang (2512.22696), Herdt (the 1125-tiling), Laczkovich.
Formalization debt, not progress on the /goal outcomes.  NO new mathematics: the content is `ZhangRat8Tri.beeson_thm107_tri`
(via `LaczFormalBZL7h16.beeson_thm107_proved`); the row I-T10.7 of the Beeson map was stale ("mapping unchecked").  This file only
removes the model-labelling convention (model angles `(alpha, pi - 3 alpha, 2 alpha)` at vertices 0, 1, 2) and states the sides as
a = side opposite alpha, b = opposite beta, c = opposite 2 alpha.
Printed: isosceles ABC with base angles alpha, N-tiled by a tile (alpha, beta, 2 alpha), alpha not in Q pi: a/b, c/a rational.
Here: target angles (alpha, alpha, pi - 2 alpha) in some vertex order (`TgtAngles`), model angles alpha, pi - 3 alpha (= beta), 2 alpha
at model vertices `s 0, s 1, s 2` for some permutation `s`.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.TheoremPConditional

namespace Erdos634.Draft.BeesonRF18
open Erdos634.Draft.LaczFormal.RG Erdos634.Geometry.Row14AnyLabel

theorem thm107_printed {N : ℕ} (D : CongruentDissection N) (s : Equiv.Perm (Fin 3)) (α : ℝ)
    (h0 : D.model.angleAt (s 0) = α) (h1 : D.model.angleAt (s 1) = Real.pi - 3 * α) (h2 : D.model.angleAt (s 2) = 2 * α)
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hT : TgtAngles D α α (Real.pi - 2 * α)) :
    ∃ r q : ℚ, dist (D.model.pts (s 1)) (D.model.pts (s 2)) = (r : ℝ) * dist (D.model.pts (s 2)) (D.model.pts (s 0)) ∧
      dist (D.model.pts (s 0)) (D.model.pts (s 1)) = (q : ℝ) * dist (D.model.pts (s 1)) (D.model.pts (s 2)) := by
  set D' := D.relabelModel s with hD'
  have hM : ∀ k, D'.model.pts k = D.model.pts (s k) := fun k => rfl
  have a0 : D'.model.angleAt 0 = α := by rw [angleAt_of_pts s hM]; exact h0
  have a1 : D'.model.angleAt 1 = Real.pi - 3 * D'.model.angleAt 0 := by
    rw [a0, angleAt_of_pts s hM]; exact h1
  have a2 : D'.model.angleAt 2 = 2 * D'.model.angleAt 0 := by
    rw [a0, angleAt_of_pts s hM]; exact h2
  have hα' : ¬ ∃ r : ℚ, D'.model.angleAt 0 = (r : ℝ) * Real.pi := by rw [a0]; exact hα
  have hT' : TgtAngles D' (D'.model.angleAt 0) (D'.model.angleAt 0) (Real.pi - 2 * D'.model.angleAt 0) := by
    rw [a0]; exact hT
  obtain ⟨r, q, hr, hq⟩ := ZhangRat8Tri.beeson_thm107_tri D' a1 a2 hα' hT'
  refine ⟨r, q, ?_, ?_⟩
  · have : slen D'.toRegion 0 = dist (D.model.pts (s 1)) (D.model.pts (s 2)) := rfl
    have h' : slen D'.toRegion 1 = dist (D.model.pts (s 2)) (D.model.pts (s 0)) := rfl
    rw [← this, ← h']; exact hr
  · have e0 : slen D'.toRegion 0 = dist (D.model.pts (s 1)) (D.model.pts (s 2)) := rfl
    have e2 : slen D'.toRegion 2 = dist (D.model.pts (s 0)) (D.model.pts (s 1)) := rfl
    rw [← e0, ← e2]; exact hq

/-- Non-vacuity: the certified 1125-tiling (isosceles triangle, tile (64, 80, 96)) satisfies every hypothesis of `thm107_printed`. -/
theorem thm107_printed_wit : ∃ (N : ℕ) (D : CongruentDissection N) (s : Equiv.Perm (Fin 3)) (α : ℝ),
    D.model.angleAt (s 0) = α ∧ D.model.angleAt (s 1) = Real.pi - 3 * α ∧ D.model.angleAt (s 2) = 2 * α ∧
    (¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) ∧ TgtAngles D α α (Real.pi - 2 * α) ∧
    ∃ r q : ℚ, dist (D.model.pts (s 1)) (D.model.pts (s 2)) = (r : ℝ) * dist (D.model.pts (s 2)) (D.model.pts (s 0)) ∧
      dist (D.model.pts (s 0)) (D.model.pts (s 1)) = (q : ℝ) * dist (D.model.pts (s 1)) (D.model.pts (s 2)) := by
  open Erdos634.Draft.G3GControl in
  obtain ⟨σ, h0, -, h1, -, h2, -⟩ := data
  open Erdos634.Draft.G3GControl in
  have hT : TgtAngles D α α (Real.pi - 2 * α) := by
    have hsum := Erdos634.Draft.LaczFormal.angleAt_sum D.target
    refine ⟨Equiv.refl _, ?_, ?_, ?_⟩
    · exact t_ang0
    · exact t_ang1
    · show D.target.angleAt 2 = _
      linarith [t_ang0, t_ang1, hsum]
  open Erdos634.Draft.G3GControl in
  exact ⟨_, D, σ, α, h0, h1, h2, α_irr, hT, thm107_printed D σ α h0 h1 h2 α_irr hT⟩

end Erdos634.Draft.BeesonRF18

#print axioms Erdos634.Draft.BeesonRF18.thm107_printed
#print axioms Erdos634.Draft.BeesonRF18.thm107_printed_wit
