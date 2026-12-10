import Erdos634.Draft.Wk63K
import Erdos634.Draft.Wk53D
import Erdos634.Draft.Wk64B

/-!
# Wk64C: the `k` trapezoids of the spiral polygon `D` as convex quadrilaterals in the plane (atom T3-2c-b, part 1)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case II.
For `DD h gamma l c` (`K = 2h+1`), a side frame `(O, u)` and `m`: `Tq H hu O m : ConvPoly 4` is the trapezoid `T_{m+1} = w^m T_1` (`Wk53.trapQ4` in the frame at `E_m` with base direction `aV u (m gamma)`),
counterclockwise `X, V, Y, Z = Cc, Qv m, Sv m, Qv (m+1)` (`Cc = fpt O u 0 (l sin gamma)` the centre of the spiral):
* `Tq_v0 .. Tq_v3`: the four vertices in the side frame (coordinates `Qv`, `Sv` of `Wk63.vD`);
* `Tq_carrier`: `IsSymTrap gamma delta` (any `delta`); `W01_Tq`.
-/

namespace Erdos634.Draft.Wk64

open scoped Classical Fin.NatCast RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk61 Erdos634.Draft.Wk63 Real FanDat
open Erdos634.Draft.Wk38 (IsSymTrap cotR)

theorem vv_comb (u : Plane) (x y : ℝ) : vv (x • u + y • vv u) = x • vv u - y • u := by
  ext i
  fin_cases i <;> simp [vv_0, vv_1] <;> ring

noncomputable def aV (u : Plane) (θ : ℝ) : Plane := (-Real.cos θ) • u + (Real.sin θ) • vv u

theorem norm_aV {u : Plane} (hu : ‖u‖ = 1) (θ : ℝ) : ‖aV u θ‖ = 1 := by
  apply norm_one_of_sq (norm_nonneg _)
  unfold aV
  rw [norm_comb hu]
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem fpt_rot (O u : Plane) (X Y x y θ : ℝ) :
    fpt (fpt O u X Y) (aV u θ) x y = fpt O u (X - x * Real.cos θ - y * Real.sin θ) (Y + x * Real.sin θ - y * Real.cos θ) := by
  unfold fpt aV
  rw [vv_comb]
  module

section
variable {h : ℕ} {c l γ : ℝ} (H : DD h γ l c) {u : Plane} (hu : ‖u‖ = 1) (O : Plane)
include H

theorem tdat (m : ℕ) : TDat (rho c l γ ^ m * bb c l γ) (rho c l γ ^ m * l) γ := by
  have hr : 0 < rho c l γ ^ m := pow_pos H.rho_pos m
  have hc : 0 < c := lt_of_lt_of_le H.hl H.hcl
  refine ⟨by have := H.bb_pos; positivity, by have := H.hl; positivity, H.sin_g, ?_⟩
  have : rho c l γ ^ m * bb c l γ - 2 * (rho c l γ ^ m * l) * Real.cos γ = rho c l γ ^ m * c := by unfold bb; ring
  rw [this]; positivity

include hu

noncomputable def Tq (m : ℕ) : ConvPoly 4 :=
  trapQ4 (norm_aV hu ((m : ℝ) * γ)) (fpt O u (Qv c l γ m).1 (Qv c l γ m).2) (tdat H m)

theorem Tq_v0 (m : ℕ) : (Tq H hu O m).v 0 = fpt O u 0 (l * Real.sin γ) := by
  unfold Tq
  rw [trapQ4_v0, fpt_rot]
  unfold Qv
  simp only
  congr 1 <;> ring

theorem Tq_v1 (m : ℕ) : (Tq H hu O m).v 1 = fpt O u (Qv c l γ m).1 (Qv c l γ m).2 := by
  unfold Tq
  rw [trapQ4_v1, fpt_zero]

theorem Tq_v2 (m : ℕ) : (Tq H hu O m).v 2 = fpt O u (Sv c l γ m).1 (Sv c l γ m).2 := by
  unfold Tq
  rw [trapQ4_v2, fpt_rot]
  unfold Qv Sv MX MY bb
  simp only
  have e : ((m : ℝ) + 1) * γ = (m : ℝ) * γ + γ := by ring
  rw [e, Real.cos_add, Real.sin_add]
  congr 1 <;> ring

theorem Tq_v3 (m : ℕ) : (Tq H hu O m).v 3 = fpt O u (Qv c l γ (m + 1)).1 (Qv c l γ (m + 1)).2 := by
  unfold Tq
  rw [trapQ4_v3, fpt_rot]
  have hrb := H.rho_b
  have e : (((m + 1 : ℕ) : ℝ)) * γ = (m : ℝ) * γ + γ := by push_cast; ring
  unfold Qv
  simp only
  rw [e, Real.cos_add, Real.sin_add, pow_succ]
  have : rho c l γ ^ m * rho c l γ * bb c l γ = rho c l γ ^ m * l := by rw [mul_assoc, hrb]
  congr 1
  · linear_combination (Real.cos ((m : ℝ) * γ) * Real.cos γ - Real.sin ((m : ℝ) * γ) * Real.sin γ) * (-this) + 0
  · linear_combination (Real.sin ((m : ℝ) * γ) * Real.cos γ + Real.cos ((m : ℝ) * γ) * Real.sin γ) * this + 0

end

end Erdos634.Draft.Wk64
