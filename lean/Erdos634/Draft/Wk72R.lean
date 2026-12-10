import Erdos634.Draft.Wk72Q

/-!
# Wk72R: exact kernel test for `n = 7`: separating edges of the pairs (i, j), i < j, for the rows listed below (certificate `sepL`)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) (Thm 2, `n = 7`); data OURS (`internal notes`).  `decide +kernel` on closed terms (one theorem per row, to bound kernel memory); no `native_decide`.
-/

namespace Erdos634.Draft.Wk72

theorem sepRow9 : (List.finRange 21).all (fun j =>
    !decide ((9 : Fin 21) < j) || sepOKW A3 (W7 9) (W7 j) (sepE 9 j)) = true := by decide +kernel

theorem sepRow10 : (List.finRange 21).all (fun j =>
    !decide ((10 : Fin 21) < j) || sepOKW A3 (W7 10) (W7 j) (sepE 10 j)) = true := by decide +kernel

theorem sepRow11 : (List.finRange 21).all (fun j =>
    !decide ((11 : Fin 21) < j) || sepOKW A3 (W7 11) (W7 j) (sepE 11 j)) = true := by decide +kernel

theorem sepRow12 : (List.finRange 21).all (fun j =>
    !decide ((12 : Fin 21) < j) || sepOKW A3 (W7 12) (W7 j) (sepE 12 j)) = true := by decide +kernel

end Erdos634.Draft.Wk72
