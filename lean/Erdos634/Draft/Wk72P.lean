import Erdos634.Draft.Wk72O

/-!
# Wk72P: exact kernel test for `n = 7`: separating edges of the pairs (i, j), i < j, for the rows listed below (certificate `sepL`)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) (Thm 2, `n = 7`); data OURS (`internal notes`).  `decide +kernel` on closed terms (one theorem per row, to bound kernel memory); no `native_decide`.
-/

namespace Erdos634.Draft.Wk72

theorem sepRow3 : (List.finRange 21).all (fun j =>
    !decide ((3 : Fin 21) < j) || sepOKW A3 (W7 3) (W7 j) (sepE 3 j)) = true := by decide +kernel

theorem sepRow4 : (List.finRange 21).all (fun j =>
    !decide ((4 : Fin 21) < j) || sepOKW A3 (W7 4) (W7 j) (sepE 4 j)) = true := by decide +kernel

theorem sepRow5 : (List.finRange 21).all (fun j =>
    !decide ((5 : Fin 21) < j) || sepOKW A3 (W7 5) (W7 j) (sepE 5 j)) = true := by decide +kernel

end Erdos634.Draft.Wk72
