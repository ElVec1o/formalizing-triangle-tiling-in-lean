import Mathlib
import Erdos634.Draft.OtherSpectraFull
import Erdos634.Draft.BeesonRowPrimeL

/-!
# Beeson-Rosu (arXiv 2607.23453 v2), Section 4-7: Theorems 19, 20, 21, 22 (map rows R-T19, R-T20, R-T21, R-T22)

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (printed theorems, v2), Beeson-Zhang (Conjecture 4 of Zhang
for Theorem 22), Laczkovich (DCG 48 (2012), DM 140), Paliy.  Formalization debt, not progress on the /goal outcomes.

Statement shape (exactly the printed one).  A triangle `T` is cut into `N` congruent copies of the tile with sides
`K (a,b,c)`, `(a,b,c)` natural numbers without a common factor (`gcd (gcd a b) c = 1`), `c^2 = a^2+b^2+ab`, tile angles
`(alpha, pi/3 - alpha, 2pi/3)` (`TwoPiThreeData`); the angles of `T` are the printed triple.  Conclusion: `N` equals
the printed formula for a positive integer `lam`, and `N` is not prime.
The printed hypothesis "T has incommensurable angles" is not assumed: `alpha notin Q pi` follows from the tile
(`RSGWire.irrPi_of_model`), so the Lean theorems are at least as strong.  Proofs: `RSGWire.bridge_irr` (real
dissection -> shape of the table, integer scale, area equation) via `OtherSpectraFull.bridge_named`, then arithmetic
(`rl13_pairwise`, `rl16_composite`).  The tile symmetric under swapping the roles of alpha and beta is covered by
renaming `(a,b)`.
-/

open scoped Classical

namespace Erdos634.Draft.BeesonMap23

open Erdos634.Geometry Erdos634.Draft.TheoremPConditional Erdos634.Draft.FDDShapes
  Erdos634.Draft.RSBSine Erdos634.Draft.RSBCorner Erdos634.Draft.RSBArea Erdos634.Draft.RSGWire
  Erdos634.Draft.OtherSpectraFull

variable {N : ℕ}

private theorem pos_ab {D : CongruentDissection N} {α K : ℝ} (hK : 0 < K) {a b c : ℕ}
    (hm : D.model.TwoPiThreeData α (K * a) (K * b) (K * c)) : 0 < a ∧ 0 < b := by
  obtain ⟨-, hcK, haK, hbK⟩ := cos_alpha_of_TwoPiThree D.model hm
  refine ⟨?_, ?_⟩
  · have : (0 : ℝ) < a := (pos_iff_pos_of_mul_pos haK).mp hK
    exact_mod_cast this
  · have : (0 : ℝ) < b := (pos_iff_pos_of_mul_pos hbK).mp hK
    exact_mod_cast this

/-- **R-T19, printed Theorem 19.**  Target angles `(alpha, 2alpha, 3beta)`: `N = 3 lam^2 (a+2b)(a+b)`, not prime. -/
theorem thm19 (D : CongruentDissection N) {α K : ℝ} (hK : 0 < K) (a b c : ℕ)
    (hg : Nat.gcd (Nat.gcd a b) c = 1) (hc : c ^ 2 = a ^ 2 + b ^ 2 + a * b)
    (hm : D.model.TwoPiThreeData α (K * a) (K * b) (K * c))
    (ht : TgtAngles D α (2 * α) (3 * (Real.pi / 3 - α))) :
    (∃ l : ℕ, 0 < l ∧ N = 3 * l ^ 2 * (a + 2 * b) * (a + b)) ∧ ¬ Nat.Prime N := by
  obtain ⟨hab, -, -⟩ := Erdos634.BeesonRow.rl13_pairwise a b c hc hg
  have hc' : c ^ 2 = a ^ 2 + a * b + b ^ 2 := by rw [hc]; ring
  obtain ⟨ha, hb⟩ := pos_ab hK hm
  obtain ⟨σ, k, hk, -, harea⟩ := bridge_named D hK a b c hab hc' hm Shape.F3
    (triple_of_tgt D Shape.F3 ht (by simp [Shape.triple] <;> ring) (by simp [Shape.triple] <;> ring)
      (by simp [Shape.triple] <;> ring))
  have hN : N = 3 * (a + b) * (a + 2 * b) * k ^ 2 := (scalene_N0 a b k N).2.1.mp harea
  have hform : N = 3 * k ^ 2 * (a + 2 * b) * (a + b) := by rw [hN]; ring
  refine ⟨⟨k, hk, hform⟩, ?_⟩
  rw [hform, show 3 * k ^ 2 * (a + 2 * b) * (a + b) = (3 * k ^ 2 * (a + 2 * b)) * (a + b) by ring]
  have : 0 < k ^ 2 := by positivity
  exact Nat.not_prime_mul (by nlinarith) (by omega)

/-- **R-T20, printed Theorem 20.**  Target angles `(alpha, 2beta, 2alpha+beta)`: `N = lam^2 (2a+b)(a+b)`, not prime. -/
theorem thm20 (D : CongruentDissection N) {α K : ℝ} (hK : 0 < K) (a b c : ℕ)
    (hg : Nat.gcd (Nat.gcd a b) c = 1) (hc : c ^ 2 = a ^ 2 + b ^ 2 + a * b)
    (hm : D.model.TwoPiThreeData α (K * a) (K * b) (K * c))
    (ht : TgtAngles D α (2 * (Real.pi / 3 - α)) (2 * α + (Real.pi / 3 - α))) :
    (∃ l : ℕ, 0 < l ∧ N = l ^ 2 * (2 * a + b) * (a + b)) ∧ ¬ Nat.Prime N := by
  obtain ⟨hab, -, -⟩ := Erdos634.BeesonRow.rl13_pairwise a b c hc hg
  have hc' : c ^ 2 = a ^ 2 + a * b + b ^ 2 := by rw [hc]; ring
  obtain ⟨ha, hb⟩ := pos_ab hK hm
  obtain ⟨σ, k, hk, -, harea⟩ := bridge_named D hK a b c hab hc' hm Shape.F4
    (triple_of_tgt D Shape.F4 ht (by simp [Shape.triple] <;> ring) (by simp [Shape.triple] <;> ring)
      (by simp [Shape.triple] <;> ring))
  have hN : N = (a + b) * (2 * a + b) * k ^ 2 := (scalene_N0 a b k N).2.2.1.mp harea
  have hform : N = k ^ 2 * (2 * a + b) * (a + b) := by rw [hN]; ring
  refine ⟨⟨k, hk, hform⟩, ?_⟩
  rw [hform, show k ^ 2 * (2 * a + b) * (a + b) = (k ^ 2 * (2 * a + b)) * (a + b) by ring]
  have : 0 < k ^ 2 := by positivity
  exact Nat.not_prime_mul (by nlinarith) (by omega)

/-- **R-T21, printed Theorem 21.**  Target angles `(alpha, alpha+beta, alpha+2beta)`: `N = lam^2 (a+b)/b` with
`b | lam^2` (stated as `N b = lam^2 (a+b)`, `b | lam^2`, and `N = (lam^2/b)(a+b)`), not prime. -/
theorem thm21 (D : CongruentDissection N) {α K : ℝ} (hK : 0 < K) (a b c : ℕ)
    (hg : Nat.gcd (Nat.gcd a b) c = 1) (hc : c ^ 2 = a ^ 2 + b ^ 2 + a * b)
    (hm : D.model.TwoPiThreeData α (K * a) (K * b) (K * c))
    (ht : TgtAngles D α (α + (Real.pi / 3 - α)) (α + 2 * (Real.pi / 3 - α))) :
    (∃ l : ℕ, 0 < l ∧ b ∣ l ^ 2 ∧ N * b = l ^ 2 * (a + b) ∧ N = (l ^ 2 / b) * (a + b)) ∧
      ¬ Nat.Prime N := by
  obtain ⟨hab, -, -⟩ := Erdos634.BeesonRow.rl13_pairwise a b c hc hg
  have hc' : c ^ 2 = a ^ 2 + a * b + b ^ 2 := by rw [hc]; ring
  obtain ⟨ha, hb⟩ := pos_ab hK hm
  obtain ⟨σ, k, hk, -, harea⟩ := bridge_named D hK a b c hab hc' hm Shape.F1
    (triple_of_tgt D Shape.F1 ht (by simp [Shape.triple] <;> ring) (by simp [Shape.triple] <;> ring)
      (by simp [Shape.triple] <;> ring))
  have h : N * b = k ^ 2 * (a + b) := harea
  have hcb : Nat.Coprime b (a + b) := Nat.coprime_add_self_right.mpr hab.symm
  have hbk : b ∣ k ^ 2 := by
    have : b ∣ k ^ 2 * (a + b) := ⟨N, by rw [← h]; ring⟩
    exact hcb.dvd_of_dvd_mul_right this
  obtain ⟨m, hm'⟩ := hbk
  have hNm : N = m * (a + b) := by
    apply Nat.eq_of_mul_eq_mul_right hb
    rw [h, hm']; ring
  have hdiv : k ^ 2 / b = m := by rw [hm']; exact Nat.mul_div_cancel_left _ hb
  refine ⟨⟨k, hk, ⟨m, hm'⟩, h, by rw [hdiv]; exact hNm⟩, ?_⟩
  exact F1_not_prime a b c k N ha hb hab hc' hk h

/-- **R-T22, printed Theorem 22** (Zhang's Conjecture 4 for `a != b`; here with no extra hypothesis).
Target angles `(2alpha, 2beta, alpha+beta)`: `N = lam^2 (a+2b)(2a+b)`, not prime. -/
theorem thm22 (D : CongruentDissection N) {α K : ℝ} (hK : 0 < K) (a b c : ℕ)
    (hg : Nat.gcd (Nat.gcd a b) c = 1) (hc : c ^ 2 = a ^ 2 + b ^ 2 + a * b)
    (hm : D.model.TwoPiThreeData α (K * a) (K * b) (K * c))
    (ht : TgtAngles D (2 * α) (2 * (Real.pi / 3 - α)) (α + (Real.pi / 3 - α))) :
    (∃ l : ℕ, 0 < l ∧ N = l ^ 2 * (a + 2 * b) * (2 * a + b)) ∧ ¬ Nat.Prime N := by
  obtain ⟨hab, -, -⟩ := Erdos634.BeesonRow.rl13_pairwise a b c hc hg
  have hc' : c ^ 2 = a ^ 2 + a * b + b ^ 2 := by rw [hc]; ring
  obtain ⟨ha, hb⟩ := pos_ab hK hm
  obtain ⟨σ, k, hk, -, harea⟩ := bridge_named D hK a b c hab hc' hm Shape.F2
    (triple_of_tgt D Shape.F2 ht (by simp [Shape.triple] <;> ring) (by simp [Shape.triple] <;> ring)
      (by simp [Shape.triple] <;> ring))
  have hN : N = (a + 2 * b) * (2 * a + b) * k ^ 2 := (scalene_N0 a b k N).1.mp harea
  have hform : N = k ^ 2 * (a + 2 * b) * (2 * a + b) := by rw [hN]; ring
  refine ⟨⟨k, hk, hform⟩, ?_⟩
  rw [hform, show k ^ 2 * (a + 2 * b) * (2 * a + b) = (k ^ 2 * (a + 2 * b)) * (2 * a + b) by ring]
  have : 0 < k ^ 2 := by positivity
  exact Nat.not_prime_mul (by nlinarith) (by omega)

/-- Arithmetic witness: the tile `(3,5,7)` satisfies the printed hypotheses, and the printed formulas give
Figure 2's `N = 312` (Theorem 19, `lam = 1`), all non-prime.  The `TwoPiThreeData` hypothesis is witnessed on a real
dissection by `RSBWitness.hm357`; a real dissection with target angles of the four shapes is not built here. -/
theorem wit_formulas :
    Nat.gcd (Nat.gcd 3 5) 7 = 1 ∧ (7 : ℕ) ^ 2 = 3 ^ 2 + 5 ^ 2 + 3 * 5 ∧
    3 * 1 ^ 2 * (3 + 2 * 5) * (3 + 5) = 312 ∧ ¬ Nat.Prime 312 := by
  refine ⟨by decide, by decide, by decide, by norm_num⟩

end Erdos634.Draft.BeesonMap23
