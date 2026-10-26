import Mathlib
import Erdos634.Draft.B633NL4b
import Erdos634.Draft.B633NL5
import Erdos634.R143TilingBridge

/-!
# B633NL5b: Example 6.1 of Beeson-Laczkovich-Zhang, the tiling by 3575 tiles: REAL `CongruentDissection 3575`

NOTE, UNAUDITED.  Credit: Beeson-Laczkovich-Zhang (Example 6.1: "The numbers of tiles required are 3575 and 126720"), Michael Beeson (the 143-tiling), Laczkovich (the ladder), Beeson-Rosu.
`T = (2 alpha, 2 beta, pi/3)` with `cos alpha = 13/14` (sides `39 : 55 : 49`) is tiled by the tile `(3,5,7)` in 143 tiles (the kernel-checked 143-tiling, `R143TilingBridge`); scaled by 5 it is cut into `5 * 5` copies of that
triangle (`ladder_piece`) and each copy into the 143-tiling (`B633NL4b.refine_t`): `CongruentDissection (5 * 5 * 1 * 143)`, `5 * 5 * 143 = 3575`.  Its target is the 5-fold homothetic copy of the 143-tiling's target, whose squared sides
are `5^2 * (298116, 470596, 592900) = 25 * 14^2 * (39^2, 49^2, 55^2)`, i.e. sides `5 * 14 * (39, 49, 55)`; the tile has squared sides `(1764, 4900, 9604) = 14^2 (3^2, 5^2, 7^2)`.  The 126720-tile tiling by `S` is the existence
half of Prop 31 (`B633NH.prop31_printed`); only its AREA count is checked (`B633NL5.ex61_counts`).
-/

open Erdos634.Geometry Erdos634.Draft.TheoremPConditional

namespace Erdos634.Draft.B633NL5b

theorem ex61_tiling_3575 : ∃ (D0 : CongruentDissection 143) (D : CongruentDissection 3575),
    D.model = D0.model ∧ D.target.Congruent (Erdos634.Realizable.scaleTri 5 (by norm_num) D0.target) ∧
    dist (D0.target.pts 0) (D0.target.pts 1) ^ 2 = 298116 ∧ dist (D0.target.pts 1) (D0.target.pts 2) ^ 2 = 470596 ∧
    dist (D0.target.pts 2) (D0.target.pts 0) ^ 2 = 592900 ∧
    dist (D0.model.pts 0) (D0.model.pts 1) ^ 2 = 1764 ∧ dist (D0.model.pts 1) (D0.model.pts 2) ^ 2 = 4900 ∧
    dist (D0.model.pts 2) (D0.model.pts 0) ^ 2 = 9604 := by
  obtain ⟨D0, t01, t12, t20, m01, m12, m20⟩ := Erdos634.R143TilingBridge.r143_dissection_shape
  have hd : ∀ x y : Plane, dist (AffineMap.homothety (D0.target.pts 0) (5 : ℝ) x) (AffineMap.homothety (D0.target.pts 0) (5 : ℝ) y)
      = (5 : ℕ) * dist x y := by
    intro x y; rw [Erdos634.Realizable.dist_homothety]; norm_num
  obtain ⟨E, hEt, hEm⟩ := Erdos634.Draft.SumTwoSquares.ladder_piece D0.target D0.target
    (Erdos634.Realizable.scaleTri 5 (by norm_num) D0.target) 5 (by norm_num) (Tri.Congruent.refl _)
    (by simp only [Erdos634.Realizable.scaleTri_pts]; exact hd _ _)
    (by simp only [Erdos634.Realizable.scaleTri_pts]; exact hd _ _)
    (by simp only [Erdos634.Realizable.scaleTri_pts]; exact hd _ _)
  obtain ⟨F, hFt, hFm⟩ := Erdos634.Draft.B633NL4b.refine_t E D0 (by rw [hEm]; exact Tri.Congruent.refl _)
  have key : ∃ D : CongruentDissection (5 * 5 * 1 * 143), D.model = D0.model ∧
      D.target.Congruent (Erdos634.Realizable.scaleTri 5 (by norm_num) D0.target) :=
    ⟨F, hFm, by rw [hFt]; exact hEt⟩
  have hn : 5 * 5 * 1 * 143 = 3575 := by norm_num
  rw [hn] at key
  obtain ⟨D, h1, h2⟩ := key
  exact ⟨D0, D, h1, h2, t01, t12, t20, m01, m12, m20⟩

end Erdos634.Draft.B633NL5b

#print axioms Erdos634.Draft.B633NL5b.ex61_tiling_3575
