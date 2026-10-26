import Mathlib
import Erdos634.Draft.BRPFX1
import Erdos634.Draft.BRPFB
import Erdos634.Draft.BeesonFan9Wit31

/-!
# BRPFX2: the residual hypothesis `K*M < K^2 - M^2` (i.e. `a < b`) of `BRPFB.lemma36_v3` (R-L36): what this file records (and what it does NOT)

This file does NOT derive an ordering `a < b < c` for R-L31 from the hypotheses.  It records only the counterexample `(M, K) = (2, 3)` (`a = 6 > b = 5`) showing `a < b` is not implied by `0 < M < K`, `gcd = 1`, and the model-side witnesses on the real 28-tiling.

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Lemmas 31, 36 and Theorem 37), Beeson (the 28-tiling), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.

* `hkm_not_derivable`: the hypothesis `K M < K^2 - M^2` of Lemma 36 (`a < b` for the tile `(mk, k^2-m^2, k^2)`) is NOT a consequence of `0 < M < K`, `gcd(M, K) = 1`: `(M, K) = (2, 3)` gives `a = 6 > b = 5`.  So it
  cannot be derived inside the lemma; it is the ordering `a < b` used by the printed Lemma 31 (the printed text of Lemma 31 / 36 does not state it; recorded as a printed issue).
* `real28_model_ratios`: on the REAL 28-tiling the tile has sides `(a, b, c) = (2, 3, 4) = (K M, K^2 - M^2, K^2)` with `(M, K) = (1, 2)`: `0 < M < K`, coprime, `K M < K^2 - M^2`, `3 alpha + 2 beta = pi`, `alpha` irrational:
  every MODEL-side hypothesis of `lemma36_v3` (including the residual one) holds on a real dissection.
* The TARGET-side hypotheses of Lemma 36 (an isosceles `(beta, beta, 3 alpha)` target whose equal sides have length `lam K^3`) cannot be added: Theorem 37 (`thm37_j1`, hypothesis-free) says no `CongruentDissection` has them with `j = 1`,
  so the conjunction is hollow by design (a theorem whose full hypothesis set is unsatisfiable proves nothing, recorded; the pieces are witnessed separately here and for the 143-tiling by `BeesonFan9.lemma31_hyps_witness`,
  which exhibits `a < b < c` (the distance inequalities) together with the non-collinearity facts on a real dissection).
-/

namespace Erdos634.Draft.BRPFX2

theorem hkm_not_derivable : ∃ M K : ℤ, 0 < M ∧ M < K ∧ IsCoprime M K ∧ ¬ K * M < K ^ 2 - M ^ 2 :=
  ⟨2, 3, by norm_num, by norm_num, by rw [Int.isCoprime_iff_gcd_eq_one]; decide, by norm_num⟩

theorem hkm_satisfiable : ∃ M K : ℤ, 0 < M ∧ M < K ∧ IsCoprime M K ∧ K * M < K ^ 2 - M ^ 2 :=
  ⟨1, 2, by norm_num, by norm_num, by rw [Int.isCoprime_iff_gcd_eq_one]; decide, by norm_num⟩

theorem real28_model_ratios : ∃ (D : Erdos634.Geometry.CongruentDissection 28) (α β a b c : ℝ) (M K : ℤ),
    0 < M ∧ M < K ∧ IsCoprime M K ∧ K * M < K ^ 2 - M ^ 2 ∧
    a = (K : ℝ) * M ∧ b = (K : ℝ) ^ 2 - (M : ℝ) ^ 2 ∧ c = (K : ℝ) ^ 2 ∧
    3 * α + 2 * β = Real.pi ∧ (¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) ∧ D.model.ThreeAlphaData α β a b c := by
  obtain ⟨D, α, β, a, b, c, hrel, hd, hP0, hP1, hP2, hns, ha, hb, hc⟩ := Erdos634.Draft.BeesonMap28a.t10_witness
  have hns' : ¬ Erdos634.BeesonColoring.Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) α β (2 * α + β) := by
    rw [hP0, hP1, hP2]; exact hns
  have hirr := Erdos634.BeesonH1.lemma1_unconditional D hrel hd hns'
  refine ⟨D, α, β, a, b, c, 1, 2, by norm_num, by norm_num, by rw [Int.isCoprime_iff_gcd_eq_one]; decide, by norm_num,
    by rw [ha]; norm_num, by rw [hb]; norm_num, by rw [hc]; norm_num, hrel, hirr, hd⟩

end Erdos634.Draft.BRPFX2
