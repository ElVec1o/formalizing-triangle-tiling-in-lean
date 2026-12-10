import Erdos634.Draft.Wk72L

/-!
# Wk72M: exact kernel test `vtx7` for `n = 7`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) (Thm 2, `n = 7`); data OURS (`internal notes`).  `decide +kernel` on a closed term; no `native_decide`.
-/

namespace Erdos634.Draft.Wk72

theorem vtx7 : (List.finRange 21).all (fun i => vtxOK C7 (pd7 i) (W7 i)) = true := by decide +kernel

end Erdos634.Draft.Wk72
