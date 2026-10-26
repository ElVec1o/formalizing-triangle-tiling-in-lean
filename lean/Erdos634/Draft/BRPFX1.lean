import Mathlib
import Erdos634.Draft.BRPFA
import Erdos634.Draft.BeesonFan4L23Wit

/-!
# BRPFX1: the irrational-alpha hypothesis of the v3 wrappers `r_l39_v3`, `r_t41_v3` instantiated on the REAL 28-tiling

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Lemma 39, Theorem 41), Beeson (the 28-tiling, tile (2,3,4), 1206.2229 Thm 11), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
Formalization debt, not progress on the /goal outcomes.
`BeesonMap28a.t10_witness` is a real `CongruentDissection 28` of the triquadratic triangle with target angles `(2 alpha, beta, alpha + beta)`, `3 alpha + 2 beta = pi`; `alpha / pi` is irrational
(`BeesonH1.lemma1_unconditional`, as in `BeesonFan4.lemma23_witness`).  Here all hypotheses of the printed Lemma 39 / Theorem 41 (including "alpha not a rational multiple of pi") are exhibited together.
-/

open Erdos634.Geometry

namespace Erdos634.Draft.BRPFX1

theorem real28_hyps : ∃ (D : CongruentDissection 28) (α β a b c : ℝ), 0 < α ∧ 0 < β ∧ (¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) ∧
    3 * α + 2 * β = Real.pi ∧ D.model.ThreeAlphaData α β a b c ∧ D.target.angleAt 0 = 2 * α ∧ D.target.angleAt 1 = β ∧
    D.target.angleAt 2 = α + β := by
  obtain ⟨D, α, β, a, b, c, hrel, hd, hP0, hP1, hP2, hns, -, -, -⟩ := Erdos634.Draft.BeesonMap28a.t10_witness
  have hns' : ¬ Erdos634.BeesonColoring.Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) α β (2 * α + β) := by
    rw [hP0, hP1, hP2]; exact hns
  have hα := Erdos634.BeesonH1.lemma1_unconditional D hrel hd hns'
  have hαpos : 0 < α := by
    have := Erdos634.MarchFlank.cornerAngle_pos D.target 0
    have e : D.target.angleAt 0 = 2 * α := hP0
    linarith [show 0 < D.target.angleAt 0 from this]
  have hβpos : 0 < β := by
    have : 0 < D.target.angleAt 1 := Erdos634.MarchFlank.cornerAngle_pos D.target 1
    rw [hP1] at this; exact this
  exact ⟨D, α, β, a, b, c, hαpos, hβpos, hα, hrel, hd, hP0, hP1, hP2⟩

/-- Lemma 39 (v3 wrapper) applied to the real 28-tiling: `(M, K)` with `M^2 < 28`, `M^2 + 28 = 2 K^2` and the three target side relations. -/
theorem r_l39_on28 : ∃ (D : CongruentDissection 28) (M K : ℕ), 0 < M ∧ 0 < K ∧ M ^ 2 < 28 ∧ M ^ 2 + 28 = 2 * K ^ 2 := by
  obtain ⟨D, α, β, a, b, c, hα, hβ, hirr, hrel, hd, h0, h1, h2⟩ := real28_hyps
  obtain ⟨M, K, hM, hK, hlt, heq, -⟩ := Erdos634.Draft.BRPFA.r_l39_v3 D hα hβ hirr hrel hd h0 h1 h2
  exact ⟨D, M, K, hM, hK, hlt, heq⟩

/-- Theorem 41 (v3 wrapper) applied to the real 28-tiling: `28 = j^2 (2 k^2 - m^2)`, `j >= 2`, so 28 is not squarefree. -/
theorem r_t41_on28 : ∃ (D : CongruentDissection 28) (j m k : ℤ), 2 ≤ j ∧ (28 : ℤ) = j ^ 2 * (2 * k ^ 2 - m ^ 2) ∧ ¬ Squarefree 28 := by
  obtain ⟨D, α, β, a, b, c, hα, hβ, hirr, hrel, hd, h0, h1, h2⟩ := real28_hyps
  obtain ⟨j, m, k, hj, hN, hsf⟩ := Erdos634.Draft.BRPFA.r_t41_v3 D hα hβ hirr hrel hd h0 h1 h2
  exact ⟨D, j, m, k, hj, by exact_mod_cast hN, hsf⟩

end Erdos634.Draft.BRPFX1

#print axioms Erdos634.Draft.BRPFX1.real28_hyps
#print axioms Erdos634.Draft.BRPFX1.r_l39_on28
#print axioms Erdos634.Draft.BRPFX1.r_t41_on28
