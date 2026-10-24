import Mathlib
import Erdos634.Draft.BeesonOther1206FL8
import Erdos634.Draft.TheoremPConditional
import Erdos634.AngleSumDissection

/-!
# Beeson TT-II (arXiv 1206.2230), Lemma 13 (trigonometric ratios for `3 alpha + 2 beta = pi`)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.2230 Lemma 13; its numbering is missing in the pdftotext of the map, the statement was
located at lines 1726-1770 of the extracted text), Laczkovich, Zhang, Herdt, Rosu, Paliy.  Formalization debt.

With `gamma = pi - alpha - beta` and `s = 2 sin (alpha/2)`:
`sin gamma = cos (alpha/2)`, `sin alpha = s sin gamma`, `sin beta = (1 - s^2) sin gamma`, `2 cos alpha = 2 - s^2`.
Not among the refuted TT-II statements.  Pure trigonometry: there is nothing to witness beyond `3 alpha + 2 beta = pi`.
-/

namespace Erdos634.Draft.BeesonOther1206H3

theorem tt2_l13 (α β : ℝ) (h : 3 * α + 2 * β = Real.pi) :
    Real.sin (Real.pi - α - β) = Real.cos (α / 2) ∧
    Real.sin α = (2 * Real.sin (α / 2)) * Real.sin (Real.pi - α - β) ∧
    Real.sin β = (1 - (2 * Real.sin (α / 2)) ^ 2) * Real.sin (Real.pi - α - β) ∧
    2 * Real.cos α = 2 - (2 * Real.sin (α / 2)) ^ 2 := by
  have hg : Real.sin (Real.pi - α - β) = Real.cos (α / 2) := by
    rw [show Real.pi - α - β = Real.pi - (α + β) by ring, Real.sin_pi_sub, ← Real.cos_pi_div_two_sub]
    congr 1; linarith
  have hsc := Real.sin_sq_add_cos_sq (α / 2)
  refine ⟨hg, ?_, ?_, ?_⟩
  · have hs2 : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
      rw [← Real.sin_two_mul]; congr 1; ring
    rw [hg, hs2]
  · have hb : β = Real.pi / 2 - 3 * (α / 2) := by linarith
    rw [hg, hb, Real.sin_pi_div_two_sub, Real.cos_three_mul]
    linear_combination (4 * Real.cos (α / 2)) * hsc
  · have hc2 : Real.cos α = 2 * Real.cos (α / 2) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]; congr 1; ring
    rw [hc2]; linear_combination 4 * hsc

#print axioms tt2_l13


open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.SideWall Erdos634.Draft.TheoremPConditional in
/-- **TT-II Lemma 9 (without the printed "five tiles share vertices" hypothesis, which is not needed).**  `3 alpha + 2 beta = pi`,
target angles `(2 alpha, beta, alpha + beta)` in some order, model angle `gamma = pi - alpha - beta` at index `2`: every side of the
target carries a `c` edge (the third entry of each row of the `d` matrix is nonzero: `e, f, r != 0`). -/
theorem tt2_l9 {N : ℕ} (hN : 0 < N) (D : CongruentDissection N) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (h : 3 * α + 2 * β = Real.pi) (hmγ : D.model.angleAt 2 = Real.pi - α - β)
    (ht : TgtAngles D (2 * α) β (α + β)) (k : Fin 3) :
    ∃ (i : Fin N) (a : Fin 3), wallFun D.target k ((D.tile i).pts a) = 0 ∧
      wallFun D.target k ((D.tile i).pts (a + 1)) = 0 ∧
      dist ((D.tile i).pts a) ((D.tile i).pts (a + 1)) = dist (D.model.pts 0) (D.model.pts 1) := by
  obtain ⟨σ, h0, h1, h2⟩ := ht
  have hm : mA D 2 = Real.pi - α - β := hmγ
  have hbig : Real.pi / 2 < mA D 2 := by rw [hm]; linarith
  have hlt : ∀ j : Fin 3, D.target.localAngle (D.target.pts j) < mA D 2 := by
    intro j
    rw [Tri.localAngle_vertex]
    obtain ⟨m, rfl⟩ := σ.surjective j
    rw [hm]
    fin_cases m
    · show D.target.angleAt (σ 0) < _
      rw [h0]; linarith
    · show D.target.angleAt (σ 1) < _
      rw [h1]; linarith
    · show D.target.angleAt (σ 2) < _
      rw [h2]; linarith
  exact Erdos634.BeesonOther1206FL8.tt5_l6_side_has_c hN D k hbig (hlt k) (hlt (k + 1))

#print axioms tt2_l9

end Erdos634.Draft.BeesonOther1206H3
