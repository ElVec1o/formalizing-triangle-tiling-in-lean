import Mathlib
import Erdos634.Draft.BeesonMap31e

/-!
# BRPF A: Beeson-Rosu v3 delta wrappers (R-L39, R-T41 with the printed hypothesis "alpha not a rational multiple of pi")

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Lemma 39, Theorem 41), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
Formalization debt, not progress on the /goal outcomes.

v3 added the hypothesis "alpha is not a rational multiple of pi" to Lemma 39 and Theorem 41.  Our theorems `triquad_dis`, `r_t41_unc` assume instead
`not Triple3 (2a) b (a+b) a b (2a+b)` (the target is not similar to the tile).  That hypothesis follows from `0 < alpha`, `0 < beta` alone (six permutations
all fail), so the Lean theorems are stronger and the printed ones are consequences; the wrappers below carry the printed hypothesis (unused).
-/

namespace Erdos634.Draft.BRPFA

open Erdos634.Geometry Erdos634.BeesonColoring

theorem not_triple3_triquad {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ¬ Triple3 (2 * α) β (α + β) α β (2 * α + β) := by
  unfold Triple3
  rintro (⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩) <;> linarith

theorem r_l39_v3 {N : ℕ} (D : CongruentDissection N) {α β a b c : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (hd : D.model.ThreeAlphaData α β a b c)
    (hP0 : D.target.angleAt 0 = 2 * α) (hP1 : D.target.angleAt 1 = β) (hP2 : D.target.angleAt 2 = α + β) :
    ∃ M K : ℕ, 0 < M ∧ 0 < K ∧ M ^ 2 < N ∧ M ^ 2 + N = 2 * K ^ 2 ∧
      D.target.oppLen 2 = K * c ∧ D.target.oppLen 1 = K * b ∧ D.target.oppLen 0 = M * (b + c) := by
  obtain ⟨M, K, hM, hK, hlt, heq, -, -, -, hZ, hY, hX, -⟩ :=
    Erdos634.Draft.BeesonMap28b.triquad_dis D hrel hd hP0 hP1 hP2 (not_triple3_triquad hα hβ)
  exact ⟨M, K, hM, hK, hlt, heq, hZ, hY, hX⟩

theorem r_t41_v3 {N : ℕ} (D : CongruentDissection N) {α β a b c : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (hd : D.model.ThreeAlphaData α β a b c)
    (hP0 : D.target.angleAt 0 = 2 * α) (hP1 : D.target.angleAt 1 = β) (hP2 : D.target.angleAt 2 = α + β) :
    ∃ j m k : ℤ, 2 ≤ j ∧ (N : ℤ) = j ^ 2 * (2 * k ^ 2 - m ^ 2) ∧ ¬ Squarefree N :=
  Erdos634.BeesonMap31e.r_t41_unc D hrel hd hP0 hP1 hP2 (not_triple3_triquad hα hβ)

end Erdos634.Draft.BRPFA

#print axioms Erdos634.Draft.BRPFA.r_l39_v3
#print axioms Erdos634.Draft.BRPFA.r_t41_v3
