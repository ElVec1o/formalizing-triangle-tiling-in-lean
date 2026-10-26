import Mathlib
import Erdos634.Draft.BRPFF
import Erdos634.Draft.LaczFormalL56Final
import Erdos634.Draft.LaczFormalL6Rat
import Erdos634.Draft.FluxCRow5TwoPiThreeFull

/-!
# W1L2: printed Theorem 3 of Beeson-Rosu (an equilateral triangle `N`-tiled, `N > 3`, forces `N` not prime), UNRESTRICTED (every `N`)

NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012) Thm 3.3; Discrete Math. 140 (1995) Thms 3.3, 5.1, 5.4), Michael Beeson ("Tiling an equilateral triangle", the irrational `pi/3` and `2pi/3` cases),
Michael Beeson and Rosu (arXiv 2607.23453 v3, Thm 3 and its proof), Beeson-Zhang, Bonfioli, Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.

`BRPFF.CitedThm3` is restricted to prime `N = 3 (mod 4)` and was proved from `theoremP_6`.  Here the printed statement is proved for every `CongruentDissection N`
by the PRINTED case split of Beeson-Rosu's proof: `LaczFormal.equilateral_classification` (the five tile shapes (i)-(v), a Lean theorem) and then, shape by shape,
(i) `equilateral_tile_i` (`N` a square), (ii) `equilateral_tile_ii` (`N = m^2` or `3 q^2`), (iii) `equilateral_tile_iii` (`N = 2 n^2` or `6 n^2`),
(iv), (v) `Row5.theoremE_full` (Beeson's Theorems 3 and 6, irrational angle).  It does not use `theoremP_6`.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal Erdos634.Draft.BRPFF

namespace Erdos634.Draft.W1L2

/-- **Printed Theorem 3, unrestricted.** -/
def W1Thm3 : Prop := ∀ (N : ℕ) (D : CongruentDissection N), Equilateral D → 3 < N → ¬ N.Prime

theorem not_prime_sq {N m : ℕ} (h : N = m ^ 2) : ¬ N.Prime := by
  subst h
  intro hp
  have := hp.eq_one_of_pow
  omega

theorem w1_thm3 : W1Thm3 := by
  intro N D hE h3 hp
  have hP : ∀ k, D.target.angleAt k = Real.pi / 3 := hE
  rcases equilateral_classification D hE with ⟨α, hα, ht⟩ | ⟨α, hα, ht⟩ | ht | ht | ht
  · obtain ⟨σ, h0, h1, h2⟩ := ht
    exact Erdos634.Geometry.Row5TwoPiThreeFull.Row5.theoremE_full D hα
      (Or.inl ⟨σ, h0, rfl, h1, rfl, h2, rfl⟩) hP ⟨hp, h3⟩
  · obtain ⟨σ, h0, h1, h2⟩ := ht
    exact Erdos634.Geometry.Row5TwoPiThreeFull.Row5.theoremE_full D hα
      (Or.inr ⟨σ, h0, rfl, h1, rfl, h2, rfl⟩) hP ⟨hp, h3⟩
  · obtain ⟨m, hm⟩ := equilateral_tile_i D hE ht
    exact not_prime_sq hm hp
  · rcases equilateral_tile_ii D hE ht with ⟨m, hm⟩ | ⟨q, hq⟩
    · exact not_prime_sq hm hp
    · have h3d : 3 ∣ N := ⟨q ^ 2, hq⟩
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (by exact_mod_cast h3d)
      omega
  · rcases equilateral_tile_iii D hE ht with ⟨n, hn⟩ | ⟨n, hn⟩
    · have h2d : 2 ∣ N := ⟨n ^ 2, hn⟩
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2d
      omega
    · have h2d : 2 ∣ N := ⟨3 * n ^ 2, by rw [hn]; ring⟩
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2d
      omega

theorem citedThm3_of_w1 (h : W1Thm3) : CitedThm3 := fun N D hN _ h3 hE => h N D hE h3 hN

end Erdos634.Draft.W1L2

#print axioms Erdos634.Draft.W1L2.w1_thm3
