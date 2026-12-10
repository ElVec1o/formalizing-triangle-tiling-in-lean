import Erdos634.Draft.Wk72S

/-!
# Wk72T: exact kernel test for `n = 7`: separating edges of the pairs (i, j), i < j, for the rows listed below (certificate `sepL`)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) (Thm 2, `n = 7`); data OURS (`internal notes`).  `decide +kernel` on closed terms (one theorem per row, to bound kernel memory); no `native_decide`.
-/

namespace Erdos634.Draft.Wk72

theorem sepRow18 : (List.finRange 21).all (fun j =>
    !decide ((18 : Fin 21) < j) || sepOKW A3 (W7 18) (W7 j) (sepE 18 j)) = true := by decide +kernel

theorem sepRow19 : (List.finRange 21).all (fun j =>
    !decide ((19 : Fin 21) < j) || sepOKW A3 (W7 19) (W7 j) (sepE 19 j)) = true := by decide +kernel

theorem sepRow20 : (List.finRange 21).all (fun j =>
    !decide ((20 : Fin 21) < j) || sepOKW A3 (W7 20) (W7 j) (sepE 20 j)) = true := by decide +kernel

end Erdos634.Draft.Wk72
