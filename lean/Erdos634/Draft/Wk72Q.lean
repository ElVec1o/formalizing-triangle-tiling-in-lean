import Erdos634.Draft.Wk72P

/-!
# Wk72Q: exact kernel test for `n = 7`: separating edges of the pairs (i, j), i < j, for the rows listed below (certificate `sepL`)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) (Thm 2, `n = 7`); data OURS (`internal notes`).  `decide +kernel` on closed terms (one theorem per row, to bound kernel memory); no `native_decide`.
-/

namespace Erdos634.Draft.Wk72

theorem sepRow6 : (List.finRange 21).all (fun j =>
    !decide ((6 : Fin 21) < j) || sepOKW A3 (W7 6) (W7 j) (sepE 6 j)) = true := by decide +kernel

theorem sepRow7 : (List.finRange 21).all (fun j =>
    !decide ((7 : Fin 21) < j) || sepOKW A3 (W7 7) (W7 j) (sepE 7 j)) = true := by decide +kernel

theorem sepRow8 : (List.finRange 21).all (fun j =>
    !decide ((8 : Fin 21) < j) || sepOKW A3 (W7 8) (W7 j) (sepE 8 j)) = true := by decide +kernel

end Erdos634.Draft.Wk72
