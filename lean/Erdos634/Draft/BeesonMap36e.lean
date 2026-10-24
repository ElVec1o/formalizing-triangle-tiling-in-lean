import Mathlib
import Erdos634.Draft.BeesonMap36d
import Erdos634.Draft.BeesonMap35a

/-!
# Beeson 1206.1974 v7, Theorem 7.8 and Corollary 7.9 on a real `CongruentDissection`: what is in Lean (batch 36e)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemmas 7.4-7.7, Theorem 7.8, Corollary 7.9), Beeson-Rosu, Laczkovich,
Zhang, Paliy.  Formalization debt, not progress on the /goal outcomes.

Setting: `D` a `CongruentDissection N` (any `N`, reflections allowed) of an isosceles, NOT equilateral target with equal angles at two
vertices, by a tile with angles `(alpha, beta, pi/2)`.

* `iso_forms`: (Lemma 7.7 + angle bookkeeping) the data are, after renaming `alpha <-> beta`, `TileAngles D a b (pi/2)` and
  `TgtAngles D b b (2 a)`.
* `thm78_real`: either the printed conclusion (i)-(iv) holds (`Thm78Conc N`, the disjunction of `BeesonMap24c`), or we are in the
  IRRATIONAL branch `a/pi notin Q` with `N` even and `N` not twice a square, and the printed last step (`2N` is a sum of two rational
  squares, hence `N` is a sum of two squares, via Lemma 7.5(i): `a, b` are rational multiples of `lam`) is NOT derived.
  The rational branch is complete (square, twice a square, `6 k^2`).
* `c79_real`: printed Corollary 7.9, first clause, with the missing exception: `N` prime forces `N = 2`.  The second clause
  (`N = 2 p`, `p = 3 (mod 4)`) needs the missing step above and is not obtained.
-/

open scoped Classical

namespace Erdos634.BeesonMap36

open Erdos634.Geometry Erdos634.Draft.LaczFormal Erdos634.Draft.TheoremPConditional Erdos634.BeesonMap34 Erdos634.BeesonMap35
  Erdos634.BeesonMap24c

theorem iso_forms {N : ℕ} (D : CongruentDissection N)
    (hiso : ∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j) (hne : ¬ Equilateral D)
    {α β : ℝ} (ht : TileAngles D α β (Real.pi / 2)) :
    ∃ a b : ℝ, TileAngles D a b (Real.pi / 2) ∧ TgtAngles D b b (2 * a) := by
  have hpi := Real.pi_pos
  have hs := tile_sum ht
  obtain ⟨i, j, hij, hij'⟩ := hiso
  have hbase := lemma77 D ⟨i, j, hij, hij'⟩ hne ht i j hij hij'
  obtain ⟨τ, hτ0, hτ1⟩ := Erdos634.Geometry.Row3.RP.perm_exists i j 0 1 hij (by decide)
  have hsum : D.target.angleAt (τ 0) + D.target.angleAt (τ 1) + D.target.angleAt (τ 2) = Real.pi := by
    have h1 := D.target.angleAt_sum
    have := Equiv.sum_comp τ (fun k => D.target.angleAt k)
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at this
    linarith
  rw [hτ0, hτ1] at hsum
  rcases hbase with h | h
  · -- base angle alpha: swap the roles
    refine ⟨β, α, ht.swap, τ, ?_, ?_, ?_⟩
    · rw [hτ0]; exact h
    · rw [hτ1, ← hij']; exact h
    · rw [hτ0, hτ1] at *; linarith
  · refine ⟨α, β, ht, τ, ?_, ?_, ?_⟩
    · rw [hτ0]; exact h
    · rw [hτ1, ← hij']; exact h
    · rw [hτ0, hτ1] at *; linarith

theorem thm78_real {N : ℕ} (D : CongruentDissection N)
    (hiso : ∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j) (hne : ¬ Equilateral D)
    {α β : ℝ} (ht : TileAngles D α β (Real.pi / 2)) :
    Thm78Conc N ∨ ∃ a b : ℝ, TileAngles D a b (Real.pi / 2) ∧ TgtAngles D b b (2 * a) ∧
      IrrPi a ∧ Even N ∧ ¬ ∃ k : ℕ, N = 2 * k ^ 2 := by
  obtain ⟨a, b, hab, hg⟩ := iso_forms D hiso hne ht
  by_cases hq : ∃ q : ℚ, a = q * Real.pi
  · left
    rcases rat_branch D hab hg hq with ⟨k, hk⟩ | h | h
    · exact Or.inl ⟨k, by rw [hk]; ring⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · by_cases h2 : ∃ k : ℕ, N = 2 * k ^ 2
    · exact Or.inl (Or.inr (Or.inl h2))
    · right
      have hirr : IrrPi a := hq
      have hs := tile_sum hab
      obtain ⟨hp0, hp1, -⟩ := tile_pos hab
      obtain ⟨ρ, r0, r1, r2⟩ := hab
      obtain ⟨σ, s0, s1, s2⟩ := hg
      have hpi := Real.pi_pos
      have hev : Even N := by
        have hb : b = Real.pi / 2 - a := by linarith
        refine Erdos634.Geometry.Row3.RP.row3_RP_even_any_label D hp0 (by linarith) (irrational_of_irrPi hirr)
          (p := ρ 0) (q := ρ 2) (fun h => by have := ρ.injective h; exact absurd this (by decide)) r0 r2
          (γ := Real.pi / 2 - a) (Or.inr rfl) (i := σ 0) (j := σ 1)
          (fun h => by have := σ.injective h; exact absurd this (by decide)) (by rw [s0, hb]) (by rw [s1, hb])
      exact ⟨a, b, ⟨ρ, r0, r1, r2⟩, ⟨σ, s0, s1, s2⟩, hirr, hev, h2⟩

/-- **Printed Corollary 7.9, first clause, with the exception `N = 2` that the print omits**, on a real dissection:
a right tile on an isosceles non-equilateral target with `N` prime forces `N = 2`. -/
theorem c79_real {N : ℕ} (D : CongruentDissection N)
    (hiso : ∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j) (hne : ¬ Equilateral D)
    {α β : ℝ} (ht : TileAngles D α β (Real.pi / 2)) (hp : N.Prime) : N = 2 := by
  rcases thm78_real D hiso hne ht with h | ⟨-, -, -, -, -, hev, -⟩
  · exact c79_prime h hp
  · exact prime_even hp (even_iff_two_dvd.mp hev)

#print axioms Erdos634.BeesonMap36.thm78_real
#print axioms Erdos634.BeesonMap36.c79_real

end Erdos634.BeesonMap36
