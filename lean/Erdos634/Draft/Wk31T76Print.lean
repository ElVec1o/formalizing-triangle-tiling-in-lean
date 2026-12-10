import Mathlib
import Erdos634.Draft.Wk31L74PrintWit

/-!
# Wk31: Beeson 1206.1974 v9, Theorem 7.6 as printed in v9 (row I-T7.6)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v9, Theorem 7.6), Beeson-Rosu, Laczkovich, Zhang, Paliy.

The row's note ("print has two slips, Case 1 concludes N even (i); clause (iii) omits the equilateral case") was written against v7.
The v9 print (Integers 26 (2026)) reads:

  Theorem 7.6.  Suppose ABC is isosceles with base angles beta, or ABC is equilateral, and ABC is tiled by a triangle T similar to
  half of ABC.  If alpha is a rational multiple of pi, then either
  (i) N is even and N/2 is a square, or (ii) N is a square and beta = pi/4 and ABC has base angles pi/4, or
  (iii) N/2 is three times a square, and the tile is a 30-60-90 triangle: either beta = pi/6 and alpha = pi/3 (ABC has angles
        (pi/6, pi/6, 2 pi/3)) or beta = pi/3 and alpha = pi/6 (ABC equilateral).

and the proof now has `N = (p+r)^2` in Case 1.  So in v9 both slips are fixed and the printed statement is exactly the corrected form
`BeesonMap36.rat_branch_angles`.  Here it is stated in the printed wording:
* hypotheses: a real `CongruentDissection` (any N, isometries incl. reflections), tile angles `(alpha, beta, pi/2)` (the tile is
  similar to half of ABC: ABC has angles `(beta, beta, 2 alpha)`; this includes the equilateral case `beta = 2 alpha = pi/3`),
  `alpha` a rational multiple of pi;
* conclusion (i) `N = 2 m^2` (= N even and N/2 a square), (ii) `N` a square and `beta = pi/4` (base angles pi/4), (iii) `N/2 = 3 k^2`
  (`N = 6 k^2`) and the two angle pairs.
Witness: the hypotheses hold on the 4-tile right isosceles dissection (`witD_angles`), N = 4, case (ii).  Case (iii) has NO real witness
in the corpus (the 6-tile dissection of the equilateral triangle into 30-60-90 tiles, and the 54-tile Figure 5 tiling, are not built):
named gap for the "witness for every conclusion" standard, not a gap in the theorem.
-/

open scoped Classical

namespace Erdos634.Wk31

open Erdos634.Geometry Erdos634.Draft.LaczFormal Erdos634.Draft.TheoremPConditional Erdos634.BeesonMap36

theorem thm76_printed {N : ℕ} (D : CongruentDissection N) {α β : ℝ} (ht : TileAngles D α β (Real.pi / 2))
    (hg : TgtAngles D β β (2 * α)) (hq : ∃ q : ℚ, α = q * Real.pi) :
    (Even N ∧ ∃ m : ℕ, N = 2 * m ^ 2) ∨
    (IsSquare N ∧ β = Real.pi / 4) ∨
    (∃ k : ℕ, N = 6 * k ^ 2 ∧ ((β = Real.pi / 6 ∧ α = Real.pi / 3) ∨ (β = Real.pi / 3 ∧ α = Real.pi / 6))) := by
  rcases rat_branch_angles D ht hg hq with ⟨k, hk⟩ | ⟨h, -, hb⟩ | ⟨k, hk, ha, hb⟩ | ⟨k, hk, ha, hb⟩
  · exact Or.inl ⟨⟨k ^ 2, by rw [hk]; ring⟩, k, hk⟩
  · exact Or.inr (Or.inl ⟨h, hb⟩)
  · exact Or.inr (Or.inr ⟨k, hk, Or.inl ⟨hb, ha⟩⟩)
  · exact Or.inr (Or.inr ⟨k, hk, Or.inr ⟨hb, ha⟩⟩)

/-- the hypotheses of `thm76_printed` are satisfied by a real dissection (4 tiles), and the conclusion holds there (case (ii)). -/
theorem thm76_printed_witness :
    ∃ (N : ℕ) (D : CongruentDissection N) (α β : ℝ), TileAngles D α β (Real.pi / 2) ∧ TgtAngles D β β (2 * α) ∧
      (∃ q : ℚ, α = q * Real.pi) ∧ IsSquare N ∧ β = Real.pi / 4 := by
  obtain ⟨h1, h2⟩ := witD_angles
  exact ⟨2 * 2, Erdos634.BeesonFan2.witD, _, _, h1, h2, ⟨1 / 4, by push_cast; ring⟩, ⟨2, rfl⟩, rfl⟩

end Erdos634.Wk31

#print axioms Erdos634.Wk31.thm76_printed
#print axioms Erdos634.Wk31.thm76_printed_witness
