import Mathlib
import Erdos634.Draft.B633NL3
import Erdos634.Draft.BeesonFan4L23Wit

/-!
# B633NL3b: non-vacuity witness for Theorem 32 (3) (`B633NL3`): the 28-tiling

NOTE, UNAUDITED.  Credit: Beeson (the 28-tiling, tile (2,3,4), target (12,14,16): `BeesonMap28a.t10_witness`), Beeson-Laczkovich-Zhang (Thm 32), Beeson-Rosu.
The 28-tiling of the triquadratic triangle `T = (2 alpha, beta, alpha + beta)` (`3 alpha + 2 beta = pi`, `alpha / pi` irrational) is a non-reptile tiling of a non-isosceles triangle with `N = 28` NOT a square, and `T` is in NEITHER exceptional case:
`not Part1` (no angle `pi/3`) and `not Part2` (no angle double another).  `thm32_three_witness` proves these hypotheses; `thm32_three_applied` obtains from `thm32_three_rows` that `T` matches exactly one row (it is row 5, `C = A/2 + B`;
that identification is not asserted here), and `thm32_three_tile_applied` the tile statement for the pair `(D, D)`.
-/

open Real Erdos634.Geometry Erdos634.Draft.TheoremPConditional Erdos634.Draft.B633NL3

namespace Erdos634.Draft.B633NL3b

theorem perm_of_similar {N : ℕ} (D : CongruentDissection N) (h : SimilarTM D) :
    [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm
      [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] := by
  obtain ⟨μ, τ, hτ⟩ := h
  have h1 := Erdos634.Draft.BeesonOther633F.perm_ofPerm D.model.angleAt τ
  have e : ∀ k, D.target.angleAt k = D.model.angleAt (τ k) := fun k => (hτ k).1
  rw [e 0, e 1, e 2]; exact h1

theorem thm32_three_witness : ∃ D : CongruentDissection 28,
    (∀ i j : Fin 3, i ≠ j → D.target.angleAt i ≠ D.target.angleAt j) ∧ ¬ SimilarTM D ∧ ¬ IsSquare 28 ∧
    ¬ Part1 [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] ∧
    ¬ Part2 [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] := by
  have hpi := pi_pos
  obtain ⟨D, α, β, a, b, c, hrel, hd, hP0, hP1, hP2, hns, -, -, -⟩ := Erdos634.Draft.BeesonMap28a.t10_witness
  have hns' : ¬ Erdos634.BeesonColoring.Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) α β (2 * α + β) := by
    rw [hP0, hP1, hP2]; exact hns
  have hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * π := Erdos634.BeesonH1.lemma1_unconditional D hrel hd hns'
  have hα : 0 < α := by
    have := Erdos634.MarchFlank.cornerAngle_pos D.target 0
    have e : D.target.angleAt 0 = 2 * α := hP0
    show 0 < α
    linarith [show 0 < D.target.angleAt 0 from this]
  have hβ : 0 < β := by
    have : 0 < D.target.angleAt 1 := Erdos634.MarchFlank.cornerAngle_pos D.target 1
    rw [hP1] at this; exact this
  refine ⟨D, ?_, ?_, ?_, ?_, ?_⟩
  · have d01 : D.target.angleAt 0 ≠ D.target.angleAt 1 := by
      rw [hP0, hP1]; intro h; exact hirr ⟨1 / 7, by push_cast; linarith⟩
    have d02 : D.target.angleAt 0 ≠ D.target.angleAt 2 := by
      rw [hP0, hP2]; intro h; exact hirr ⟨1 / 5, by push_cast; linarith⟩
    have d12 : D.target.angleAt 1 ≠ D.target.angleAt 2 := by
      rw [hP1, hP2]; intro h; linarith
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact d01 | exact d01.symm | exact d02 | exact d02.symm | exact d12 | exact d12.symm
  · intro hs
    have hp := perm_of_similar D hs
    have hmod : [α, β, 2 * α + β].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] := by
      obtain ⟨σ, h0, -, h1, -, h2, -⟩ := hd
      have := Erdos634.Draft.BeesonOther633F.perm_ofPerm D.model.angleAt σ
      rw [h0, h1, h2] at this; exact this
    have hp' : [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm [α, β, 2 * α + β] := hp.trans hmod.symm
    exact hns' (Erdos634.Draft.BeesonOther633C.perm3 hp')
  · norm_num [IsSquare]
  · rintro ⟨A, B, hP, -, -⟩
    rw [hP0, hP1, hP2] at hP
    have hm : π / 3 ∈ [2 * α, β, α + β] := hP.subset (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h
    · exact hirr ⟨1 / 6, by push_cast; linarith⟩
    · exact hirr ⟨1 / 9, by push_cast; linarith⟩
    · exact hirr ⟨1 / 3, by push_cast; linarith⟩
  · rintro ⟨A, hP, -, -⟩
    rw [hP0, hP1, hP2] at hP
    rcases Erdos634.Draft.BeesonOther633C.perm3 hP with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · exact hirr ⟨1 / 11, by push_cast; linarith⟩
    · exact hirr ⟨1 / 9, by push_cast; linarith⟩
    · exact hirr ⟨1 / 5, by push_cast; linarith⟩
    · exact hirr ⟨1 / 5, by push_cast; linarith⟩
    · linarith
    · linarith

theorem thm32_three_applied : ∃ D : CongruentDissection 28,
    ∃! i : Fin 6, MatchRow i [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] := by
  obtain ⟨D, h1, h2, -, h3, h4⟩ := thm32_three_witness
  exact ⟨D, thm32_three_rows D h1 h2 h3 h4⟩

theorem thm32_three_tile_applied : ∃ D : CongruentDissection 28,
    [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2].Perm
      [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] := by
  obtain ⟨D, h1, h2, -, h3, h4⟩ := thm32_three_witness
  exact ⟨D, thm32_three_tile D D h1 (List.Perm.refl _) (fun h => h2 (by
      obtain ⟨σ, hσ⟩ := Erdos634.Draft.BeesonOther633I.perm_equiv (a := D.target.angleAt) (b := D.model.angleAt) h
      exact Erdos634.Draft.W1L1.similar_of_angles D σ (fun k => (hσ k).symm))) (fun h => h2 (by
      obtain ⟨σ, hσ⟩ := Erdos634.Draft.BeesonOther633I.perm_equiv (a := D.target.angleAt) (b := D.model.angleAt) h
      exact Erdos634.Draft.W1L1.similar_of_angles D σ (fun k => (hσ k).symm))) h3 h4⟩

end Erdos634.Draft.B633NL3b

#print axioms Erdos634.Draft.B633NL3b.thm32_three_witness
#print axioms Erdos634.Draft.B633NL3b.thm32_three_applied
#print axioms Erdos634.Draft.B633NL3b.thm32_three_tile_applied
