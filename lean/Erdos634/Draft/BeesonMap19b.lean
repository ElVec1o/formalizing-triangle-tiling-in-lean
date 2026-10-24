import Mathlib
import Erdos634.Draft.LaczFormalT6
import Erdos634.Draft.LaczFormalSWWExist
import Erdos634.Draft.BeesonRowSect10

/-!
# Beeson-Rosu Corollary 6 (prime N), and a witness for the relation-lattice lemma (Beeson Lemma 28)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4), Beeson-Rosu (Thm 5, Cor 6), Snover-Waiveris-Williams (1991),
Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal.

`prime_reptile` (R-C6): if `N` is a prime other than 2 and 3 and the target of a congruent dissection is similar to the tile, then
`N = 1 mod 4`, `N = A^2 + B^2` and the tile is a right triangle with legs `A : B`.  It is `reptile_SWW` plus arithmetic:
a prime is not a square; `3 m^2` prime forces `N = 3`; and a prime `N != 2` that is a sum of two squares is `1 mod 4`.
Witness: `N = 5` (`sww_sumsq_N5`).  `lemma28_wit` instantiates `BeesonRow.lemma28` (rank-2 lattice, unique coordinates).
-/

namespace Erdos634.Draft.BeesonMap19b

open Erdos634.Geometry Erdos634.Draft.LaczFormal Erdos634.Draft.TheoremPConditional

theorem prime_reptile {N : ℕ} (hN : N.Prime) (h2 : N ≠ 2) (h3 : N ≠ 3) (D : CongruentDissection N) (hs : SimilarTM D) :
    N % 4 = 1 ∧ ∃ A B : ℕ, N = A ^ 2 + B ^ 2 ∧ RightLegs D A B := by
  rcases reptile_SWW D hs with hsq | ⟨A, B, hAB, hR⟩ | ⟨⟨m, hm⟩, -⟩
  · exfalso
    obtain ⟨r, hr⟩ := hsq
    have : r ∣ N := ⟨r, hr⟩
    rcases (Nat.dvd_prime hN).mp this with h | h
    · subst h; simp at hr; exact hN.one_lt.ne' (by omega)
    · subst h; nlinarith [hN.two_le]
  · refine ⟨?_, A, B, hAB, hR⟩
    have hodd : N % 2 = 1 := by
      rcases hN.eq_two_or_odd with h | h
      · exact absurd h h2
      · exact h
    have hA : A ^ 2 % 4 = 0 ∨ A ^ 2 % 4 = 1 := by
      rcases Nat.even_or_odd A with ⟨k, hk⟩ | ⟨k, hk⟩ <;> subst hk <;> ring_nf <;> omega
    have hB : B ^ 2 % 4 = 0 ∨ B ^ 2 % 4 = 1 := by
      rcases Nat.even_or_odd B with ⟨k, hk⟩ | ⟨k, hk⟩ <;> subst hk <;> ring_nf <;> omega
    omega
  · exfalso
    have : 3 ∣ N := ⟨m ^ 2, hm⟩
    rcases (Nat.dvd_prime hN).mp this with h | h
    · omega
    · exact h3 h.symm

/-- witness: `N = 5` satisfies every hypothesis of `prime_reptile`, and the conclusion holds. -/
theorem prime_reptile_wit : ∃ D : CongruentDissection 5, SimilarTM D ∧ 5 % 4 = 1 ∧
    ∃ A B : ℕ, 5 = A ^ 2 + B ^ 2 ∧ RightLegs D A B := by
  obtain ⟨D, hs, -⟩ := sww_sumsq_N5
  obtain ⟨h4, A, B, hAB, hR⟩ := prime_reptile (by norm_num) (by norm_num) (by norm_num) D hs
  exact ⟨D, hs, h4, A, B, hAB, hR⟩

/-- witness for `BeesonRow.lemma28` (relation lattice of rank 2, unique coordinates): `(m,k) = (1,2)`, `(x,y,z) = (3,2,-3)`. -/
theorem lemma28_wit : (∃! ξη : ℤ × ℤ, ((3 : ℤ), (2 : ℤ), (-3 : ℤ)) =
      (ξη.1 * (2 : ℕ) + ξη.2 * (1 : ℕ), ξη.2 * (2 : ℕ), -ξη.1 * (1 : ℕ) - ξη.2 * (2 : ℕ))) ∧
      ((2 : ℕ) : ℤ) ∣ 2 ∧ ((1 : ℕ) : ℤ) ∣ 2 + (-3) := by
  have := Erdos634.BeesonRow.lemma28 1 2 (by norm_num) (by norm_num) (by norm_num) 3 2 (-3) (by norm_num)
  simpa using this

end Erdos634.Draft.BeesonMap19b

#print axioms Erdos634.Draft.BeesonMap19b.prime_reptile
#print axioms Erdos634.Draft.BeesonMap19b.prime_reptile_wit
#print axioms Erdos634.Draft.BeesonMap19b.lemma28_wit
