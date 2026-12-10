import Erdos634.Draft.Wk64M

/-!
# Wk64N: witnesses and controls for the Case II theorems (non-vacuity)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case II.
At `k = 5` (`h = 2`, `gamma = 2 pi / 5`, `delta = 3 pi / 5`, `l = c = 1`):
* `D_trapDec_witness`: the spiral polygon of `ddWitness` is a counterclockwise `SimpleLoop 7` with a `TrapDec` into `5` trapezoids (all hypotheses of `Wk64.D_trapDec` are satisfied);
* `caseII_step_witness`: `caseII_step` applies to the trapezoid `trapU` (a labelled polygon with `gamma = 2 pi / 5`), producing a successor with `3 + 7 = 10` ... vertices: `A'.N = 4 + 5 + 2`;
* `caseII_induction_witness`: `caseII_induction` at `s = 0` applies to `trapU` (`sum p = sum r = 2`) and returns a `TrapDec` of the trapezoid;
* `control_sum_extD`: the label sums of the successor grow by `k` and `2 k`, so `Phi = sum p - sum r` drops by exactly `k`.
-/

namespace Erdos634.Draft.Wk64

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk50 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk25Shoe (shoe)
open Erdos634.Draft.Wk51 (Reg)
open Erdos634.Draft.Wk38 (TrapDec)
open Erdos634.Draft.Wk62 (PolyU)
open Erdos634.Draft.Wk63

theorem D_trapDec_witness (δ : ℝ) : ∃ (P : SimpleLoop 7) (u O : Plane), ‖u‖ = 1 ∧
    P.v = (fun j : Fin 7 => fpt O u (vD 2 1 1 (2 * Real.pi / 5) j.val).1 (vD 2 1 1 (2 * Real.pi / 5) j.val).2) ∧
    0 < shoe P.v ∧ TrapDec (2 * Real.pi / 5) δ (Reg P.v) 5 := by
  obtain ⟨P, hP⟩ := D_loop ddWitness hu0 0
  exact ⟨P, _, 0, hu0, hP, D_shoe_pos ddWitness hu0 0 P hP, D_trapDec ddWitness hu0 0 P hP δ⟩

theorem gamma5_pos : 0 < 2 * Real.pi / 5 := by positivity
theorem gamma5_lt : 2 * Real.pi / 5 < Real.pi := by linarith [Real.pi_pos]

theorem caseII_step_witness : ∃ A' : PolyU (2 * Real.pi / 5) (Real.pi - 2 * Real.pi / 5),
    ∑ j, A'.p j = ∑ j, (trapU gamma5_pos gamma5_lt).p j + (2 * 2 + 1) ∧
      ∑ j, A'.r j = ∑ j, (trapU gamma5_pos gamma5_lt).r j + 2 * (2 * 2 + 1) := by
  obtain ⟨A', hp, hr, htr⟩ := caseII_step (2 * Real.pi / 5) (Real.pi - 2 * Real.pi / 5) (by ring) (h := 2) le_rfl
    (by push_cast; ring) (trapU gamma5_pos gamma5_lt)
  exact ⟨A', hp, hr⟩

theorem caseII_induction_witness :
    ∃ j, TrapDec (2 * Real.pi / 5) (Real.pi - 2 * Real.pi / 5) (loopRegion (trapU gamma5_pos gamma5_lt).P) j :=
  caseII_induction (2 * Real.pi / 5) (Real.pi - 2 * Real.pi / 5) gamma5_pos (by linarith [Real.pi_pos]) (by ring)
    (h := 2) le_rfl (by push_cast; ring) 0 (trapU gamma5_pos gamma5_lt) (by
      show ∑ j : Fin 4, (![0, 0, 1, 1] : Fin 4 → ℕ) j = ∑ j : Fin 4, (![1, 1, 0, 0] : Fin 4 → ℕ) j + 0 * (2 * 2 + 1)
      decide)

theorem control_sum_extD (n h : ℕ) (hh : 2 ≤ h) (p r : Fin n → ℕ) :
    (∑ j : Fin (n + (2 * h + 1) + 2), pextD n h p j.val) + (∑ j : Fin n, r j) + (2 * h + 1) =
      (∑ j : Fin n, p j) + (∑ j : Fin (n + (2 * h + 1) + 2), rextD n h r j.val) := by
  rw [sum_pextD n h hh, sum_rextD n h hh]
  omega

end Erdos634.Draft.Wk64
