import Erdos634.Draft.Wk61I

/-!
# Wk61J: witness and negative controls for the fan polygon `C` (atom T3-2b)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case I.
* `fanDat_witness`: `FanDat 5 (pi/5) 1 1` (the hypotheses of `fan_trapDec` are satisfiable: `k = 5`, `gamma = pi/5`, `l = c = 1`).
* `fan_witness_trapDec`: for these data and the standard frame at the origin, the carrier of `fanC` is a nonempty `ConvPoly 7` region with `TrapDec (pi/5) delta _ 5`.
* `fan_nonempty`: the carrier contains the base point `V` (so `TrapDec` is not vacuous: each `SS m` is a genuine trapezoid, `isSymTrap_SS`).
* `control_c_zero`: the hypothesis `c > 0` is exactly what makes the polygon strictly convex: at `c = 0` one gets `2 rho cos gamma = 1` (the ratio `rho = l / b` reaches its extreme value, `G 1 = G 0`), so `two_rho_cos_lt` and the strict inequalities `G_lt` fail.
* `control_k_gamma`: the hypothesis `k gamma = pi` is needed: `FanDat 4 (pi/5) 1 1` is false.
-/

namespace Erdos634.Draft.Wk61

open scoped Classical RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.Wk50 Erdos634.Draft.Wk51
open Erdos634.Draft.Wk38 (trapCoords frImg cotR TrapDec IsSymTrap)
open Real FanDat

theorem fanDat_witness : FanDat 5 (Real.pi / 5) 1 1 :=
  ⟨by norm_num, by push_cast; ring, one_pos, one_pos⟩

theorem fan_nonempty {k : ℕ} {γ l c : ℝ} (h : FanDat k γ l c) {u : Plane} (hu : ‖u‖ = 1) (V : Plane) :
    V ∈ (fanC h hu V).carrier := by
  rw [fan_carrier_eq h hu V, Set.mem_iUnion₂]
  refine ⟨0, Finset.mem_range.2 (by have := h.hk; omega), ?_⟩
  have hr := h.rho_pos; have hb := h.bb_pos; have hl := h.hl; have hs := h.sin_g
  refine ⟨(0, 0), ?_, by simp⟩
  refine ⟨le_rfl, by positivity, by simp, by simp; positivity⟩

theorem fan_witness_trapDec (δ : ℝ) :
    ∃ (V : Plane) (u : Plane) (hu : ‖u‖ = 1), V ∈ (fanC fanDat_witness hu V).carrier ∧
      TrapDec (Real.pi / 5) δ (fanC fanDat_witness hu V).carrier 5 := by
  have hu : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : Plane)‖ = 1 := by simp
  exact ⟨0, _, hu, fan_nonempty fanDat_witness hu 0, fan_trapDec fanDat_witness hu 0 δ⟩

theorem control_c_zero {l γ : ℝ} (hl : 0 < l) (hcos : 0 < Real.cos γ) : 2 * rho 0 l γ * Real.cos γ = 1 := by
  unfold rho bb
  have : (0 : ℝ) + 2 * l * Real.cos γ ≠ 0 := by positivity
  field_simp
  ring

theorem control_k_gamma : ¬ FanDat 4 (Real.pi / 5) 1 1 := by
  intro h
  have := h.hγ
  push_cast at this
  nlinarith [Real.pi_pos]

end Erdos634.Draft.Wk61
