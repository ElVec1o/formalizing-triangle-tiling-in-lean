import Mathlib
import Erdos634.Draft.Wk32T78Print
import Erdos634.Draft.Wk32L75PrintWit
import Erdos634.Draft.LaczFormalThm33if4

/-!
# Wk32: witnesses for the hypotheses of the printed Theorem 7.8 / 7.10 / Corollary 7.9 forms (`Wk32T710Print`, `Wk32T78Print`)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v9 Theorems 7.8, 7.10, Corollary 7.9), Beeson-Rosu, Laczkovich (DCG 48 (2012) Theorem 3.3), Zhang, Paliy.

* the 10-tiling of `ISO sqrt5 (2 sqrt5)` by the legs-(1,2) right triangle (`BeesonL88B.witness_angles`) satisfies the hypotheses of `thm78_printed`, `t710_ii_only_if`
  (`10 = 2 (1^2 + 2^2)`, not twice a square), `t710_v_printed` and `c79_printed_all` (`N = 10 > 2`); the printed conclusions are instantiated;
* the equilateral 30-60-90 tiling of `Laczkovich Theorem 3.3 (ii)` (`LaczThm33If.clause_ii`) satisfies the hypotheses of `thm78_printed` through its equilateral branch.
NO real witness yet for the hypotheses of `t710_iv_only_if` (a right-tile tiling with `N = 6 k^2` and ABC not equilateral): the construction `BeesonT710.thm710_iv` exists but its
`TileAngles`/`TgtAngles` are not derived here (named gap W32-G3).
-/

open scoped Classical

namespace Erdos634.Wk32

open Erdos634.Geometry Erdos634.Draft.LaczFormal Erdos634.Draft.TheoremPConditional

theorem wit_iso {N : ℕ} {D : CongruentDissection N} {α β : ℝ} (hg : TgtAngles D β β (2 * α)) :
    ∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j := by
  obtain ⟨σ, h0, h1, -⟩ := hg
  exact ⟨σ 0, σ 1, fun h => absurd (σ.injective h) (by decide), by rw [h0, h1]⟩

theorem t710_witness_N10 :
    ∃ (N : ℕ) (D : CongruentDissection N) (α β : ℝ), TileAngles D α β (Real.pi / 2) ∧ TgtAngles D β β (2 * α) ∧
      (∃ x y : ℕ, N = 2 * (x ^ 2 + y ^ 2)) ∧ (¬ ∃ k : ℕ, N = 2 * k ^ 2) ∧ 2 < N ∧
      (∃ r p : ℕ, N = 2 * (r ^ 2 + p ^ 2) ∧ 0 < p ∧ Real.tan β = (r : ℝ) / p) ∧
      ((IsSquare N ∧ α = Real.pi / 4 ∧ β = Real.pi / 4) ∨ (∃ k : ℕ, N = 2 * k ^ 2) ∨
        (∃ k : ℕ, N = 6 * k ^ 2 ∧ (β = Real.pi / 6 ∨ α = Real.pi / 6)) ∨
        (Even N ∧ (∃ x y : ℕ, N = x ^ 2 + y ^ 2) ∧ ∃ u v : ℕ, N = 2 * (u ^ 2 + v ^ 2))) ∧
      (¬ N.Prime ∧ ∀ p : ℕ, p.Prime → N = 2 * p → p % 4 = 3 → N = 6) := by
  obtain ⟨D, α, β, ht, hg, -⟩ := Erdos634.Draft.BeesonL88.witness_angles
  have hN : Erdos634.Draft.BeesonL88.N10 = 10 := Erdos634.Draft.BeesonL88.N10_eq
  have hsum : ∃ x y : ℕ, Erdos634.Draft.BeesonL88.N10 = 2 * (x ^ 2 + y ^ 2) := ⟨1, 2, by rw [hN]; norm_num⟩
  have hns : ¬ ∃ k : ℕ, Erdos634.Draft.BeesonL88.N10 = 2 * k ^ 2 := by
    rw [hN]
    rintro ⟨k, hk⟩
    have : k ≤ 3 := by nlinarith
    interval_cases k <;> omega
  have h2 : 2 < Erdos634.Draft.BeesonL88.N10 := by rw [hN]; norm_num
  exact ⟨_, D, α, β, ht, hg, hsum, hns, h2, t710_ii_only_if D ht hg hsum hns, thm78_printed D (wit_iso hg) ht,
    c79_printed_all D (wit_iso hg) ht h2⟩

/-- the equilateral branch of `thm78_printed` is non-vacuous: an equilateral triangle tiled by the `(pi/6, pi/3, pi/2)` right tile. -/
theorem thm78_equilateral_witness :
    ∃ (N : ℕ) (D : CongruentDissection N) (α β : ℝ), Equilateral D ∧ TileAngles D α β (Real.pi / 2) ∧
      ((IsSquare N ∧ α = Real.pi / 4 ∧ β = Real.pi / 4) ∨ (∃ k : ℕ, N = 2 * k ^ 2) ∨
        (∃ k : ℕ, N = 6 * k ^ 2 ∧ (β = Real.pi / 6 ∨ α = Real.pi / 6)) ∨
        (Even N ∧ (∃ x y : ℕ, N = x ^ 2 + y ^ 2) ∧ ∃ u v : ℕ, N = 2 * (u ^ 2 + v ^ 2))) := by
  obtain ⟨N, D, hE, h⟩ := Erdos634.LaczThm33If.clause_ii
  have h' : TileAngles D (Real.pi / 6) (Real.pi / 3) (Real.pi / 2) := tileAngles_swap23 h
  have hiso : ∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j :=
    ⟨0, 1, by decide, by rw [hE 0, hE 1]⟩
  exact ⟨N, D, _, _, hE, h', thm78_printed D hiso h'⟩

end Erdos634.Wk32

#print axioms Erdos634.Wk32.t710_witness_N10
#print axioms Erdos634.Wk32.thm78_equilateral_witness
