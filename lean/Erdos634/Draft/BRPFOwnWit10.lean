import Mathlib
import Erdos634.Draft.BRPFOwnWit9
import Erdos634.Draft.BRPFOwn4n

/-!
# BRPFOwnWit10: which hypotheses of the genuine CONTRADICTION steps of the printed route hold on the real 44-tiling, and which one fails

NOTE, UNAUDITED.  Credit: Beeson and Rosu (arXiv 2607.23453 v3, Lemmas 23, 30(D), 34, Theorems 37 and 41), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.  Formalization debt (printed-route audit
gap G2/G3), not progress on the /goal outcomes.

The theorems `BRPFApex6.apex_fan`, `BRPFOwn4l.thm37_corner`, `thm37_printed_cond`, `thm37_printed_cond'`, `BRPFOwn4n.thm37_printed`, `BRPFOwn4k.corner_contra` and `BRPFOwn4o.no_j1_core_printed`
are proofs by contradiction: their joint hypotheses describe a dissection of the isosceles-beta triangle `(k^3, k^3, m (3k^2 - m^2))` by the tile `(km, k^2 - m^2, k^2)`, which does not exist
(`j = 1`); the conclusion is `False` (or, for `apex_fan`, the apex end hypothesis of Lemma 34).  On the real 44-tiling `D44s` (`(m,k) = (1,2)`, target `(16,16,22) = 2 * (8,8,11)`, scale `j = 2`):
* HOLD (`BRPFOwnWit9`, `BRPFW4S7Pos`): `hMod` (model sides `(2,3,4)`, `hasSides_model8`); the apex angle is `3 alpha` (`w_apex_tiles`: three `alpha` tiles at the apex); the base corners are `beta`
  corners with no `alpha` tile (`no_alpha_corner0`) and a unique `beta` tile (`w_unique_beta_tile`); no tile has `gamma` at a target corner (`hnoG8`); the apex end hypothesis fires (`endW44`, `L34_positive_44`);
  the side counts `2 x + 3 y + 4 z = 16`, `z >= 2` (`w_side_counts`).
* FAILS: only the TARGET-SIDE hypothesis `hT : HasSides D.target (k^3) (k^3) (m (3k^2 - m^2))` (`not_hT_44` below: the target sides are `16, 16, 22`, not `8, 8, 11`), i.e. `j = 1`.  The
  `a`-free side decompositions needed by `corner_contra` / `thm37_corner` and the conclusion `False` are therefore not contradicted by the real 44-tiling, as they must not be.
-/

open scoped Classical

namespace Erdos634.Draft.BRPFOwnWit10

open Erdos634.Geometry Erdos634.Draft.BRPFW4S7 Erdos634.Draft.BRPFOwnWit6

/-- the target of the real 44-tiling (scaled by `1/8`) has all pairwise distances `>= 16` -/
theorem target_dist_ge (i j : Fin 3) (hij : i ≠ j) : 16 ≤ dist (D44s.target.pts i) (D44s.target.pts j) := by
  have h01 : dist (D44s.target.pts 0) (D44s.target.pts 1) = 22 := by
    rw [D44s_target0, D44s_target1]
    exact dsq (x₁ := 0) (y₁ := 0) (x₂ := 22) (y₂ := 0) (by norm_num) (by norm_num)
  have h12 : dist (D44s.target.pts 1) (D44s.target.pts 2) = 16 := by
    rw [D44s_target1, D44s_target2]
    exact dsq (x₁ := 22) (y₁ := 0) (x₂ := 11) (y₂ := 3 * s15) (by norm_num) (by have := s15_sq; nlinarith)
  have h20 : dist (D44s.target.pts 2) (D44s.target.pts 0) = 16 := by
    rw [D44s_target2, D44s_target0]
    exact dsq (x₁ := 11) (y₁ := 3 * s15) (x₂ := 0) (y₂ := 0) (by norm_num) (by have := s15_sq; nlinarith)
  have f3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases f3 i with rfl | rfl | rfl <;> rcases f3 j with rfl | rfl | rfl <;>
    first | exact absurd rfl hij |
      linarith [h01, h12, h20, dist_comm (D44s.target.pts 0) (D44s.target.pts 1),
        dist_comm (D44s.target.pts 1) (D44s.target.pts 2), dist_comm (D44s.target.pts 2) (D44s.target.pts 0)]

/-- **the failing hypothesis**: the target of `D44s` does NOT have sides `(k^3, k^3, m (3k^2 - m^2)) = (8, 8, 11)` for `(m,k) = (1,2)` (it is the scale `j = 2`) -/
theorem not_hT_44 : ¬ Erdos634.Draft.FDBBaseBetaE1.HasSides D44s.target (((2 : ℕ) : ℝ) ^ 3) (((2 : ℕ) : ℝ) ^ 3)
    (((1 : ℕ) : ℝ) * (3 * ((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2)) := by
  rintro ⟨τ, h1, -, -⟩
  have := target_dist_ge (τ 1) (τ 2) (τ.injective.ne (by decide))
  rw [h1] at this
  norm_num at this

end Erdos634.Draft.BRPFOwnWit10

#print axioms Erdos634.Draft.BRPFOwnWit10.not_hT_44
#print axioms Erdos634.Draft.BRPFOwnWit9.w_side_counts
#print axioms Erdos634.Draft.BRPFOwnWit9.w_alpha_edges
#print axioms Erdos634.Draft.BRPFOwnWit9.alpha_edges_neg_control
#print axioms Erdos634.Draft.BRPFOwnWit9.w_beta_edges
#print axioms Erdos634.Draft.BRPFOwnWit9.w_apex_tiles
#print axioms Erdos634.Draft.BRPFOwnWit9.w_unique_beta_tile
#print axioms Erdos634.Draft.BRPFOwnWit9.w_corner_cards
#print axioms Erdos634.Draft.BRPFOwnWit9.w_x_zero_base
#print axioms Erdos634.Draft.BRPFOwnWit9.w_x_zero_leg
#print axioms Erdos634.Draft.BRPFOwnWit9.w_hmodel_gen
#print axioms Erdos634.Draft.BRPFOwnWit9.w_model_angle_values2
