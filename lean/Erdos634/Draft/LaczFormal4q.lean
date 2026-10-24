-- Draft/LaczFormal4q.lean -- Laczkovich, DCG 19 (1998), LEMMA 13, case 1/3 < z <= 2/3 (and x <= y), formal.
--   Printed: y >= 1/6 so q_i <= 12; some j with 0 < q_j <= 12, p_j <= 24 and some l with r_l > 0, p_l <= 24; if some i has 0 < p_i <= 120: either a pair among E_i, E_j, E_l covers all
--   coordinates (Lemma 12, |D| <= 2100) or q_j y = b_j, p_i x = b_i, r_l z = b_l; otherwise p_i > 120 on P1, |P1| < N/120, and on P2 (p = 0) either a 2x2 determinant
--   is non-zero (denominator <= 144) or all (q_i, r_i) are proportional: ratio 1 is impossible, > 1 gives N <= 40 n, < 1 gives N < 120 n: contradiction.
-- Here: every coordinate has a denominator <= 2100 (coordinatewise, as printed).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Lemma 13), Beeson, Beeson-Zhang.
import Erdos634.Draft.LaczFormal4p

open scoped BigOperators Classical

namespace Erdos634.Draft.LaczFormal4

set_option maxHeartbeats 6400000

/-- The determinant in permuted coordinates. -/
def dexp (t u : Row) (b0 b1 b2 : Fin 3) : ℤ :=
  ((t.c b1 : ℤ) * u.c b2 - t.c b2 * u.c b1) - (t.c b0 * u.c b2 - t.c b2 * u.c b0) + (t.c b0 * u.c b1 - t.c b1 * u.c b0)

theorem D3_perm (t u : Row) (a0 a1 a2 : Fin 3) (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    D3 t u = dexp t u a0 a1 a2 ∨ D3 t u = - dexp t u a0 a1 a2 := by
  unfold D3 dexp
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> simp at h01 h02 h12 <;> simp <;> first | (left; ring1) | (right; ring1)

theorem sum_filter_pos (M : Multiset Row) (f : Row → ℕ) :
    ((M.filter (fun w => 0 < f w)).map f).sum = (M.map f).sum := by
  rw [← sum_ite_eq]
  congr 1
  apply Multiset.map_congr rfl
  intro w _
  by_cases h : 0 < f w <;> simp [h] <;> omega

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.D3_perm
