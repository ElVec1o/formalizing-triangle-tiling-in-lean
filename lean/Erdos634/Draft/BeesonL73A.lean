import Mathlib

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i): the closing algebra after Corollary 7.3 (pure real arithmetic)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, proof of Lemma 7.5 (i), last paragraph of Case 1), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`rat_mult_of_c_base`: with `c = 1`, `2 lam^2 = N`, the base `|AC| = 2 a lam` composed only of `c` edges (`2 a lam = u`, `u` a natural number) and the side
`|AB| = lam` composed of `a` and `b` edges only (`lam = p a + q b`, i.e. no `c` edges, as Corollary 7.3 gives) with at least one `b` edge (`1 <= q`), both `a` and
`b` are rational multiples of `lam`.  (The case `q = 0` of the printed proof, `AB` all `a` edges, is NOT covered here.)

HYPOTHESES THAT REMAIN for Lemma75iStmt (BeesonMap36f) as of this file; this file does NOT prove it: (1) Corollary 7.3 (needs Lemma 7.2 (i), the boundary analogue, `beta < alpha` or `alpha`
irrational), (2) the decomposition of the target sides into tile edges for a tile without `a < b < c`, (3) Lemma 7.4 (`a, b in Q(lam)`) or its D != 0 branch, (4) the case `q = 0`.
-/

namespace Erdos634.Draft.BeesonL73

theorem rat_mult_of_c_base {lam a b : ℝ} {N p q u : ℕ} (hN : 0 < N) (hlam : 2 * lam ^ 2 = N) (hl0 : 0 < lam)
    (hq : 1 ≤ q) (hbase : 2 * a * lam = u) (hside : lam = p * a + q * b) :
    ∃ x z : ℚ, a = x * lam ∧ b = z * lam := by
  have hNr : (N : ℝ) ≠ 0 := by positivity
  have ha : a = ((u : ℚ) / N : ℚ) * lam := by
    push_cast
    field_simp
    nlinarith [hbase, hlam]
  refine ⟨(u : ℚ) / N, (1 - p * ((u : ℚ) / N)) / q, ha, ?_⟩
  have hqr : (q : ℝ) ≠ 0 := by positivity
  have hb : (q : ℝ) * b = lam - p * a := by linarith
  push_cast
  field_simp
  rw [ha] at hb
  push_cast at hb
  have hb' : (N : ℝ) * ((q : ℝ) * b) = N * lam - p * u * lam := by
    rw [hb]; field_simp
  nlinarith [hb']

/-- Witness: `lam = 1`, `N = 2`, `a = 1/2`, `u = 1`, `p = 1`, `q = 1`, `b = 1/2`: hypotheses hold (`2*(1/2)*1 = 1`, `1 = 1/2 + 1/2`). -/
theorem witness_rat_mult : (2 : ℝ) * (1 : ℝ) ^ 2 = ((2 : ℕ) : ℝ) ∧ 2 * (1 / 2 : ℝ) * 1 = ((1 : ℕ) : ℝ) ∧
    (1 : ℝ) = ((1 : ℕ) : ℝ) * (1 / 2) + ((1 : ℕ) : ℝ) * (1 / 2) := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end Erdos634.Draft.BeesonL73

#print axioms Erdos634.Draft.BeesonL73.rat_mult_of_c_base
