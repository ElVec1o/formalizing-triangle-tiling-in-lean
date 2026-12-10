import Erdos634.Draft.Wk72N

/-!
# Wk72O: exact kernel test for `n = 7`: separating edges of the pairs (i, j), i < j, for the rows listed below (certificate `sepL`)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) (Thm 2, `n = 7`); data OURS (`internal notes`).  `decide +kernel` on closed terms (one theorem per row, to bound kernel memory); no `native_decide`.
-/

namespace Erdos634.Draft.Wk72

theorem sepRow0 : (List.finRange 21).all (fun j =>
    !decide ((0 : Fin 21) < j) || sepOKW A3 (W7 0) (W7 j) (sepE 0 j)) = true := by decide +kernel

theorem sepRow1 : (List.finRange 21).all (fun j =>
    !decide ((1 : Fin 21) < j) || sepOKW A3 (W7 1) (W7 j) (sepE 1 j)) = true := by decide +kernel

theorem sepRow2 : (List.finRange 21).all (fun j =>
    !decide ((2 : Fin 21) < j) || sepOKW A3 (W7 2) (W7 j) (sepE 2 j)) = true := by decide +kernel

end Erdos634.Draft.Wk72
