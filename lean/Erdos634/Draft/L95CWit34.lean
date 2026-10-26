import Erdos634.Draft.LaczFormal9f

/-!
# L95C Wit34: witness for Laczkovich DM 140 (1995), Theorem 3.4, `P = {3, 5}` (Stage A, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 3.4), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt.
Formalization debt, not /goal progress.  `dm140_thm34` applied to the finite prime set `{3, 5}`: an equilateral `CongruentDissection N`
exists with `3` and `5` both of odd exponent in `N`.  (Printed proof: `q = 15`, `x = 60`, `y = 1`, `n = 60 * 62 * 121 * k^2`; our theorem
gives `N = 8 q (2q+1)(8q+1) k^2` and existence of `k`, no explicit value.)  Complements `thm34_witness` (`P = {2, 3}`).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.Draft.TheoremPConditional

namespace Erdos634.L95C

theorem l95c_thm34_witness_35 : ∃ (N : ℕ) (D : CongruentDissection N), Equilateral D ∧
    Odd (padicValNat 3 N) ∧ Odd (padicValNat 5 N) := by
  obtain ⟨N, D, hE, h⟩ := Erdos634.Laczkovich9.dm140_thm34 {3, 5} (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num)
  exact ⟨N, D, hE, h 3 (by simp), h 5 (by simp)⟩

end Erdos634.L95C

#print axioms Erdos634.L95C.l95c_thm34_witness_35
