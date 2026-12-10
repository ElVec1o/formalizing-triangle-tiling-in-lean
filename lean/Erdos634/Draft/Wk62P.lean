import Erdos634.Draft.Wk62O
import Erdos634.Draft.Wk53S

/-!
# Wk62P: witness and controls for the Case I induction (atoms T3-3e, T3-4 Case I)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case I.
* `hexU`: the regular hexagon (`Wk53S.hexP`, all angles `2 pi / 3`) as a `PolyU (pi/3) (2 pi/3)` with labels `(1, 0)` at every vertex; `sum p = 6 = 0 + 2 * 3`: it satisfies the hypotheses of `caseI_induction`
  with `k = 3`, `s = 2` (`3 * (pi/3) = pi`, `gamma != pi/2`), so the hypotheses are satisfiable and `caseI_induction` yields a `TrapDec` of it (two applications of the fan surgery, then `Wk53.lemma8`).
* `control_k_two`: `gamma = pi/2` (`k = 2`) is not a `FanDat`: the fan needs `k >= 3`.
* `control_sum_ext`: the label sums of the successor grow by `k + 1` and `2 k + 1`, so `Phi` drops by exactly `k`.
-/

namespace Erdos634.Draft.Wk62

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk53
open Erdos634.Draft.Wk38 (TrapDec)
open Erdos634.Draft.Wk61 (FanDat)

noncomputable def hexU : PolyU (Real.pi / 3) (2 * Real.pi / 3) where
  N := 6
  inst := inferInstance
  P := hexP
  ccw := hex_shoe
  p := fun _ => 1
  r := fun _ => 0
  ang := fun j => by rw [hex_corner]; push_cast; ring
  pne := fun _ => by decide

theorem hexU_sum : ∑ j, hexU.p j = ∑ j, hexU.r j + 2 * 3 := by
  show ∑ _j : Fin 6, (1 : ℕ) = ∑ _j : Fin 6, (0 : ℕ) + 2 * 3
  decide

theorem hexU_trapDec : ∃ j, TrapDec (Real.pi / 3) (2 * Real.pi / 3) (loopRegion hexU.P) j :=
  caseI_induction (Real.pi / 3) (2 * Real.pi / 3) (by positivity) (by positivity) (by ring)
    (fun h => by nlinarith [Real.pi_pos]) (k := 3) le_rfl (by push_cast; ring) 2 hexU hexU_sum

theorem control_k_two : ¬ FanDat 2 (Real.pi / 2) 1 1 := fun h => absurd h.hk (by omega)

theorem control_sum_ext (n k : ℕ) (p r : Fin n → ℕ) :
    (∑ j : Fin (n + k + 2), pext n p j.val) + (∑ j : Fin n, r j) + k =
      (∑ j : Fin n, p j) + (∑ j : Fin (n + k + 2), rext n k r j.val) := by
  rw [sum_pext, sum_rext]
  omega

end Erdos634.Draft.Wk62
