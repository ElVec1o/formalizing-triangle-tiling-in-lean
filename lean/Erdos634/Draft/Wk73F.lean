import Erdos634.Draft.Wk73C

/-!
# Wk73F: the dyadic rational `qq a = a / 2^40` (literal enclosures) and a small combinator for `range 4`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) (Thm 2); generic helper.
-/

namespace Erdos634.Draft.Wk73

def qq (a : ℤ) : ℚ := (a : ℚ) / 1099511627776

theorem range4_of_all {Q : ℕ → Bool} (h : (List.range 4).all Q = true) {k : ℕ} (hk : k < 4) : Q k = true := by
  rw [List.all_eq_true] at h
  exact h k (List.mem_range.mpr hk)

end Erdos634.Draft.Wk73
