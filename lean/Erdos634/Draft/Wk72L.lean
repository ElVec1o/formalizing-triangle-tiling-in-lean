import Erdos634.Draft.Wk72K

/-!
# Wk72L: exact kernel tests for `n = 7`, part 1: Chebyshev table, positivity, `R8 > 0`, the exact area identity

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) (Thm 2, `n = 7`); data OURS (`internal notes`).
All by `decide +kernel` on closed terms (as in `Wk56M`); no `native_decide`.
-/

namespace Erdos634.Draft.Wk72

theorem xy7_ok : xyOK C7 7 XY7 = true := by decide +kernel

theorem pos7 : (List.finRange 21).all (fun i => A3.pos (pd7 i).lam) = true := by decide +kernel

theorem R8_pos : A3.pos R87 = true := by decide +kernel

theorem area7 : areaOK16 C7 7 R87 pd7 = true := by decide +kernel

end Erdos634.Draft.Wk72
