import Erdos634.Draft.Wk72M

/-!
# Wk72N: exact kernel test `cont7` for `n = 7`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) (Thm 2, `n = 7`); data OURS (`internal notes`).  `decide +kernel` on a closed term; no `native_decide`.
-/

namespace Erdos634.Draft.Wk72

theorem cont7 : (List.finRange 21).all (fun i => containOneW A3 7 R87 XY7 (W7 i)) = true := by decide +kernel

end Erdos634.Draft.Wk72
