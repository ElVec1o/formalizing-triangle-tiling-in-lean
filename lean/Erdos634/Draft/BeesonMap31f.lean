import Mathlib
import Erdos634.Draft.BeesonMap31e
import Erdos634.Draft.BeesonMap28a

/-!
# Beeson map, batch 31f: WITNESSES for Lemma 40 in general position and for R-T41 (the hypotheses are satisfiable)

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (arXiv 2607.23453 v2, Lemma 40, Theorem 41), Beeson (1206.2229v4, Theorem 11 tiling), Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

On the REAL 28-tiling of the triquadratic triangle (`BeesonMap28a.t10_witness`, tile `(2,3,4)`, `j = 2`, `(m,k) = (1,2)`):
* `glue_trisector_applied`: every hypothesis of `BeesonMap31d.glue_trisector` is met (with `K^2 = 16`) and the glued `CongruentDissection (28 + K K)` of the isosceles triangle exists
  (general-position reproduction of the 44-tiling `BeesonMap30b.glued44`, now for the triangle read off the dissection, not coordinates);
* `r_t41_unc_applied`: `r_t41_unc` applies and returns `j >= 2` (consistent: `j = 2`).
-/

open scoped Classical
set_option linter.unusedVariables false

namespace Erdos634.BeesonMap31f

open Erdos634.Geometry Erdos634.Draft.BeesonMap27c Erdos634.Draft.BeesonMap28b Erdos634.Draft.FDBBaseBetaE1
  Erdos634.BeesonMap31d Erdos634.BeesonMap31e

theorem glue_trisector_applied : ∃ (K M : ℕ) (D : CongruentDissection 28) (D' : CongruentDissection (28 + K * K))
    (τ : Equiv.Perm (Fin 3)), 0 < M ∧ M ^ 2 + 28 = 2 * K ^ 2 ∧ D'.model = D.model ∧
      dist (D'.target.pts (τ 1)) (D'.target.pts (τ 2)) = K * 4 ∧ dist (D'.target.pts (τ 2)) (D'.target.pts (τ 0)) = K * 4 ∧
      dist (D'.target.pts (τ 0)) (D'.target.pts (τ 1)) = M * (3 + 2 * 4) := by
  obtain ⟨D, α, β, a, b, c, hrel, hd, hP0, hP1, hP2, hns, ha, hb, hc⟩ := Erdos634.Draft.BeesonMap28a.t10_witness
  obtain ⟨M, K, hM, hK, hlt, heq, hsin, hKa, hKb, hZ, hY, hX, -, -, -⟩ := triquad_dis D hrel hd hP0 hP1 hP2 hns
  subst ha hb hc
  obtain ⟨D', hDM, τ, d1, d2, d3⟩ := glue_trisector D (K := K) (M := M) hK (by norm_num) (by norm_num) (by norm_num)
    (hasSides_of_threeAlpha hd) hKa hKb hZ hY hX
  exact ⟨K, M, D, D', τ, hM, heq, hDM, d1, d2, d3⟩

theorem r_t41_unc_applied : ∃ (D : CongruentDissection 28), ∃ j m k : ℤ, 2 ≤ j ∧ (28 : ℤ) = j ^ 2 * (2 * k ^ 2 - m ^ 2) ∧ ¬ Squarefree 28 := by
  obtain ⟨D, α, β, a, b, c, hrel, hd, hP0, hP1, hP2, hns, ha, hb, hc⟩ := Erdos634.Draft.BeesonMap28a.t10_witness
  exact ⟨D, r_t41_unc D hrel hd hP0 hP1 hP2 hns⟩

end Erdos634.BeesonMap31f

#print axioms Erdos634.BeesonMap31f.glue_trisector_applied
#print axioms Erdos634.BeesonMap31f.r_t41_unc_applied
