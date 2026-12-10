import Erdos634.Draft.Wk72R

/-!
# Wk72S: exact kernel test for `n = 7`: separating edges of the pairs (i, j), i < j, for the rows listed below (certificate `sepL`)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) (Thm 2, `n = 7`); data OURS (`internal notes`).  `decide +kernel` on closed terms (one theorem per row, to bound kernel memory); no `native_decide`.
-/

namespace Erdos634.Draft.Wk72

theorem sepRow13 : (List.finRange 21).all (fun j =>
    !decide ((13 : Fin 21) < j) || sepOKW A3 (W7 13) (W7 j) (sepE 13 j)) = true := by decide +kernel

theorem sepRow14 : (List.finRange 21).all (fun j =>
    !decide ((14 : Fin 21) < j) || sepOKW A3 (W7 14) (W7 j) (sepE 14 j)) = true := by decide +kernel

theorem sepRow15 : (List.finRange 21).all (fun j =>
    !decide ((15 : Fin 21) < j) || sepOKW A3 (W7 15) (W7 j) (sepE 15 j)) = true := by decide +kernel

theorem sepRow16 : (List.finRange 21).all (fun j =>
    !decide ((16 : Fin 21) < j) || sepOKW A3 (W7 16) (W7 j) (sepE 16 j)) = true := by decide +kernel

theorem sepRow17 : (List.finRange 21).all (fun j =>
    !decide ((17 : Fin 21) < j) || sepOKW A3 (W7 17) (W7 j) (sepE 17 j)) = true := by decide +kernel

end Erdos634.Draft.Wk72
