import Mathlib
import Erdos634.Draft.BRPFF
import Erdos634.Draft.LaczFormalSWWExist

/-!
# BRPFOwnWit8: NONTRIVIAL reptile witnesses for the leaf `reptile` (`SimilarTM D`)

NOTE, UNAUDITED.  Credit: Snover, Waiveris and Williams (the reptilings `N = a^2 + b^2` of a right triangle with legs in ratio `a : b`), Beeson and Rosu (arXiv 2607.23453, Theorem 42),
Laczkovich, Bonfioli.  Formalization debt (non-vacuity of the own-route leaf hypotheses), not progress on the /goal outcomes.

`LaczFormalSWWExist.sww_sumsq_exists a b` gives a REAL `CongruentDissection (a*a + b*b)` with `SimilarTM D` and `RightLegs D a b`.  Applied to `(a, b) = (3, 4)` it is a real
reptiling of the right triangle with legs `3 : 4` (the 3-4-5 shape) into `3*3 + 4*4 = 25` congruent copies, similar to the target; applied to `(1, 2)` it gives `N = 5`.  Both satisfy the
leaf's hypothesis `SimilarTM D` (the leaf is `reptile : forall N D, SimilarTM D -> Excl N`); `Excl 25` and `Excl 5` are trivial (25 not prime; 5 is `1 mod 4`).
-/

namespace Erdos634.Draft.BRPFOwnWit8

open Erdos634.Geometry Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal

/-- a real reptiling of the 3-4-5 right triangle by `25 = 3*3 + 4*4` congruent similar copies -/
theorem reptile_witness_25 : ∃ (N : ℕ) (D : CongruentDissection N), N = 25 ∧ SimilarTM D ∧ RightLegs D 3 4 := by
  obtain ⟨D, hs, hr⟩ := sww_sumsq_exists 3 4 (by norm_num) (by norm_num)
  exact ⟨3 * 3 + 4 * 4, D, by norm_num, hs, hr⟩

/-- a real reptiling by `5 = 1 + 4` copies (legs `1 : 2`) -/
theorem reptile_witness_5 : ∃ (N : ℕ) (D : CongruentDissection N), N = 5 ∧ SimilarTM D ∧ RightLegs D 1 2 := by
  obtain ⟨D, hs, hr⟩ := sww_sumsq_N5
  exact ⟨5, D, rfl, hs, hr⟩

end Erdos634.Draft.BRPFOwnWit8

#print axioms Erdos634.Draft.BRPFOwnWit8.reptile_witness_25
#print axioms Erdos634.Draft.BRPFOwnWit8.reptile_witness_5
