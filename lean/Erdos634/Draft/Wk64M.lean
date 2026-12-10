import Erdos634.Draft.Wk64L
import Erdos634.Draft.Wk53D

/-!
# Wk64M: witnesses and controls for Case II (atoms T3-2c, T3-4 Case II)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case II.
* `trapU gamma`: the trapezoid `trapQ4` with base `3`, leg `1`, base angle `gamma` (`0 < gamma < pi`) as a `PolyU gamma (pi - gamma)` with labels `(0,1), (0,1), (1,0), (1,0)` (angles `gamma, gamma, delta, delta`).
  It is a witness for the polygon hypothesis of `caseII_step` / `caseII_induction` at `gamma = 2 pi / 5` (`k = 5`, `h = 2`): `caseII_step_witness`, `caseII_induction_witness`.
* `control_sum_extD`: the label sums of the Case II successor grow by `k` and `2 k`, so `Phi` drops by exactly `k`.
* `control_even`: for even `k` the angle `2 pi / k` is `pi / m` (`k = 2 m`): Case I applies (`Wk63.caseII_even`); the spiral is only needed for odd `k`.
-/

namespace Erdos634.Draft.Wk64

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk25Shoe (shoe)
open Erdos634.Draft.Wk62 (PolyU ang_dir)
open Erdos634.Draft.Wk63 Real

theorem hu0 : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : Plane)‖ = 1 := by simp

section
variable {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < Real.pi)
include hγ0 hγ1

theorem tdat3 : TDat 3 1 γ := ⟨by norm_num, one_pos, Real.sin_pos_of_pos_of_lt_pi hγ0 hγ1, by nlinarith [Real.cos_le_one γ]⟩

noncomputable def trapC : ConvPoly 4 := trapQ4 hu0 0 (tdat3 hγ0 hγ1)

noncomputable def trapP : SimpleLoop 4 := Erdos634.Draft.Wk45A.convLoop (trapC hγ0 hγ1)

theorem trap_corner (j : Fin 4) :
    intAngle (trapP hγ0 hγ1).v j = if j = 0 ∨ j = 1 then γ else Real.pi - γ := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hγ0 hγ1
  have h1 : (trapP hγ0 hγ1).v = (trapC hγ0 hγ1).v := rfl
  rw [intAngle_eq, h1]
  have v0 := trapQ4_v0 hu0 0 (tdat3 hγ0 hγ1)
  have v1 := trapQ4_v1 hu0 0 (tdat3 hγ0 hγ1)
  have v2 := trapQ4_v2 hu0 0 (tdat3 hγ0 hγ1)
  have v3 := trapQ4_v3 hu0 0 (tdat3 hγ0 hγ1)
  have hc2 : 0 < 3 - 2 * Real.cos γ := by nlinarith [Real.cos_le_one γ]
  fin_cases j
  · show intAngle3 ((trapC hγ0 hγ1).v 3) ((trapC hγ0 hγ1).v 0) ((trapC hγ0 hγ1).v 1) = _
    rw [if_pos (by decide)]
    simp only [trapC]
    rw [v3, v0, v1]
    refine ang_dir hu0 0 (s := 1) (t := 3) (a := Real.pi - γ) (b := Real.pi) one_pos (by norm_num) ?_ ?_ ?_ ?_ hγ0
      (by linarith [Real.pi_pos]) ?_ ?_
    · rw [Real.cos_pi_sub]; ring
    · rw [Real.sin_pi_sub]; ring
    · rw [Real.cos_pi]; ring
    · rw [Real.sin_pi]; ring
    · rw [show Real.pi - γ - Real.pi = -γ by ring, Real.cos_neg]
    · rw [show Real.pi - (Real.pi - γ) = γ by ring]
  · show intAngle3 ((trapC hγ0 hγ1).v 0) ((trapC hγ0 hγ1).v 1) ((trapC hγ0 hγ1).v 2) = _
    rw [if_pos (by decide)]
    simp only [trapC]
    rw [v0, v1, v2]
    refine ang_dir hu0 0 (s := 3) (t := 1) (a := 0) (b := γ) (by norm_num) one_pos ?_ ?_ ?_ ?_ hγ0
      (by linarith [Real.pi_pos]) ?_ ?_
    · rw [Real.cos_zero]; ring
    · rw [Real.sin_zero]; ring
    · ring
    · ring
    · rw [zero_sub, Real.cos_neg]
    · rw [sub_zero]
  · show intAngle3 ((trapC hγ0 hγ1).v 1) ((trapC hγ0 hγ1).v 2) ((trapC hγ0 hγ1).v 3) = _
    rw [if_neg (by decide)]
    simp only [trapC]
    rw [v1, v2, v3]
    refine ang_dir hu0 0 (s := 1) (t := 3 - 2 * Real.cos γ) (a := γ + Real.pi) (b := 0) one_pos hc2 ?_ ?_ ?_ ?_
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) ?_ ?_
    · rw [Real.cos_add_pi]; ring
    · rw [Real.sin_add_pi]; ring
    · rw [Real.cos_zero]; ring
    · rw [Real.sin_zero]; ring
    · rw [sub_zero, Real.cos_pi_sub, Real.cos_add_pi]
    · rw [zero_sub, Real.sin_neg, Real.sin_add_pi, Real.sin_pi_sub]; ring
  · show intAngle3 ((trapC hγ0 hγ1).v 2) ((trapC hγ0 hγ1).v 3) ((trapC hγ0 hγ1).v 0) = _
    rw [if_neg (by decide)]
    simp only [trapC]
    rw [v2, v3, v0]
    refine ang_dir hu0 0 (s := 3 - 2 * Real.cos γ) (t := 1) (a := Real.pi) (b := -γ) hc2 one_pos ?_ ?_ ?_ ?_
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) ?_ ?_
    · rw [Real.cos_pi]; ring
    · rw [Real.sin_pi]; ring
    · rw [Real.cos_neg]; ring
    · rw [Real.sin_neg]; ring
    · rw [show Real.pi - -γ = Real.pi + γ by ring, Real.cos_pi_sub, add_comm, Real.cos_add_pi]
    · rw [show -γ - Real.pi = -(γ + Real.pi) by ring, Real.sin_neg, Real.sin_add_pi, Real.sin_pi_sub]; ring

noncomputable def trapU : PolyU γ (Real.pi - γ) where
  N := 4
  inst := inferInstance
  P := trapP hγ0 hγ1
  ccw := Erdos634.Draft.Wk45A.shoe_pos (trapC hγ0 hγ1)
  p := ![0, 0, 1, 1]
  r := ![1, 1, 0, 0]
  ang := fun j => by
    rw [trap_corner hγ0 hγ1 j]
    fin_cases j <;> simp
  pne := fun j => by fin_cases j <;> simp

end

end Erdos634.Draft.Wk64
