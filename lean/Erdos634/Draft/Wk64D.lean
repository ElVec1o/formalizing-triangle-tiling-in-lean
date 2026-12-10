import Erdos634.Draft.Wk64C

/-!
# Wk64D: collinearities of the spiral polygon `D` and the edge sums of the trapezoids (atom T3-2c-b, part 2)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case II.
Plane points `Sp m = fpt O u (Sv m)` (`R_m`, a free top corner), `Qp m = fpt O u (Qv m)` (`E_m`, end of the long base), `Op` the centre of the spiral.
* `Qp_mem`: `Qp (m+1)` lies on the segment `[Sp m, Sp (m+1)]` (the top base of `T_{m+1}` and the leg of `T_{m+2}` are collinear: this is why `D` has only `k + 2` vertices);
* `Qp_K_mem`: `Qp K` lies on `[Op, Qp 0]` (`K gamma = 2 pi`: the last leg is on the first long base);
* `dpt_eq`: the vertex list `fpt O u (vD i)` of `D_loop` is `vDg Sp Qp K i`;
* `sumTq`: for any step function the four edge terms of `Tq m` are `Phi Op (Qp m) + Phi (Qp m) (Sp m) + Phi (Sp m) (Qp (m+1)) + Phi (Qp (m+1)) Op`.
-/

namespace Erdos634.Draft.Wk64

open scoped Classical Fin.NatCast RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk61 Erdos634.Draft.Wk63 Real FanDat
open Erdos634.Draft.Wk25Shoe (shoe cc cc_anti)
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

noncomputable def Sp (c l γ : ℝ) (O u : Plane) (m : ℕ) : Plane := fpt O u (Sv c l γ m).1 (Sv c l γ m).2
noncomputable def Qp (c l γ : ℝ) (O u : Plane) (m : ℕ) : Plane := fpt O u (Qv c l γ m).1 (Qv c l γ m).2
noncomputable def Op (l γ : ℝ) (O u : Plane) : Plane := fpt O u 0 (l * Real.sin γ)

theorem fpt_seg' (O u : Plane) {X1 Y1 X2 Y2 X Y a b D : ℝ} (hD : 0 < D) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = D)
    (hX : D * X = a * X1 + b * X2) (hY : D * Y = a * Y1 + b * Y2) :
    fpt O u X Y ∈ segment ℝ (fpt O u X1 Y1) (fpt O u X2 Y2) := by
  have hD0 : D ≠ 0 := hD.ne'
  refine ⟨a / D, b / D, by positivity, by positivity, by rw [← add_div, hab, div_self hD0], ?_⟩
  have hX' : X = a / D * X1 + b / D * X2 := by field_simp; linarith
  have hY' : Y = a / D * Y1 + b / D * Y2 := by field_simp; linarith
  have hβ : b / D = 1 - a / D := by
    have : a / D + b / D = 1 := by rw [← add_div, hab, div_self hD0]
    linarith
  rw [hX', hY', hβ]
  unfold fpt
  module

theorem seg_sub_edge {n : ℕ} [NeZero n] (f : Fin n → Plane) (i : Fin n) : segment ℝ (f i) (f (i + 1)) ⊆ edgeSetP f := by
  intro z hz
  unfold edgeSetP
  exact Set.mem_iUnion.mpr ⟨i, hz⟩

theorem sum_fin_range {n : ℕ} [NeZero n] (hn : 2 ≤ n) (Φ : Plane → Plane → ℝ) (f : Fin n → Plane) (w : ℕ → Plane)
    (hf : ∀ j : Fin n, f j = w j.val) :
    ∑ i : Fin n, Φ (f i) (f (i + 1)) = ∑ k ∈ Finset.range n, Φ (w k) (w (Erdos634.Draft.Wk52.nx n k)) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => Φ (w k) (w (Erdos634.Draft.Wk52.nx n k))) n]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hf i, hf (i + 1), Erdos634.Draft.Wk52.fin_val_succ hn i]

theorem cc_split {a u b : Plane} (hu : u ∈ segment ℝ a b) : cc a u + cc u b = cc a b := by
  obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hu
  have : β = 1 - α := by linarith
  subst this
  unfold cc
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

section
variable {h : ℕ} {c l γ : ℝ} (H : DD h γ l c) {u : Plane} (hu : ‖u‖ = 1) (O : Plane)
include H

theorem coll_x (m : ℕ) : (c + rho c l γ * l) * (Qv c l γ (m + 1)).1 =
    rho c l γ * l * (Sv c l γ m).1 + c * (Sv c l γ (m + 1)).1 := by
  have hrb := H.rho_b
  unfold Qv Sv MX bb at *
  simp only
  have e1 : (m : ℝ) * γ = ((m : ℝ) + 1) * γ - γ := by ring
  have e2 : (((m + 1 : ℕ) : ℝ) + 1) * γ = ((m : ℝ) + 1) * γ + γ := by push_cast; ring
  have e3 : (((m + 1 : ℕ) : ℝ)) * γ = ((m : ℝ) + 1) * γ := by push_cast; ring
  rw [e2, e3, e1, Real.cos_sub, Real.cos_add, pow_succ]
  simp only [sub_add_cancel] at *
  linear_combination (rho c l γ ^ m * rho c l γ * Real.cos (((m : ℝ) + 1) * γ) * l) * hrb

theorem coll_y (m : ℕ) : (c + rho c l γ * l) * (Qv c l γ (m + 1)).2 =
    rho c l γ * l * (Sv c l γ m).2 + c * (Sv c l γ (m + 1)).2 := by
  have hrb := H.rho_b
  unfold Qv Sv MX MY bb at *
  simp only
  have e1 : (m : ℝ) * γ = ((m : ℝ) + 1) * γ - γ := by ring
  have e2 : (((m + 1 : ℕ) : ℝ) + 1) * γ = ((m : ℝ) + 1) * γ + γ := by push_cast; ring
  have e3 : (((m + 1 : ℕ) : ℝ)) * γ = ((m : ℝ) + 1) * γ := by push_cast; ring
  rw [e2, e3, e1, Real.sin_sub, Real.sin_add, pow_succ]
  simp only [sub_add_cancel] at *
  linear_combination (-(rho c l γ ^ m * rho c l γ * Real.sin (((m : ℝ) + 1) * γ) * l)) * hrb

theorem Qp_mem (m : ℕ) : Qp c l γ O u (m + 1) ∈ segment ℝ (Sp c l γ O u m) (Sp c l γ O u (m + 1)) := by
  have hc : 0 < c := lt_of_lt_of_le H.hl H.hcl
  have hr := H.rho_pos
  have hl := H.hl
  have hrl : 0 < rho c l γ * l := mul_pos hr hl
  exact fpt_seg' O u (D := c + rho c l γ * l) (by positivity) hrl.le hc.le (by ring) (coll_x H m) (coll_y H m)

theorem Qp_K_mem : Qp c l γ O u (2 * h + 1) ∈ segment ℝ (Op l γ O u) (Qp c l γ O u 0) := by
  have hr := H.rho_pos
  have hr1 := H.rho_lt_one
  have hb := H.bb_pos
  have hK := H.hγ
  have hp : 0 < rho c l γ ^ (2 * h + 1) := pow_pos hr _
  have hp1 : rho c l γ ^ (2 * h + 1) ≤ 1 := pow_le_one₀ hr.le hr1.le
  refine fpt_seg' O u (a := 1 - rho c l γ ^ (2 * h + 1)) (b := rho c l γ ^ (2 * h + 1)) (D := 1) one_pos (by linarith) hp.le (by ring) ?_ ?_
  · unfold Qv
    simp only [hK, Real.cos_two_pi, Nat.cast_zero, zero_mul, Real.cos_zero, pow_zero]
    ring
  · unfold Qv
    simp only [hK, Real.sin_two_pi, Nat.cast_zero, zero_mul, Real.sin_zero, pow_zero]
    ring

theorem dpt_eq (i : ℕ) :
    fpt O u (vD h c l γ i).1 (vD h c l γ i).2 = vDg (Sp c l γ O u) (Qp c l γ O u) (2 * h + 1) i := by
  unfold vD vDg Sp Qp
  split_ifs <;> rfl

include hu

section
variable (Φ : Plane → Plane → ℝ)

theorem sumTq (m : ℕ) :
    ∑ i : Fin 4, Φ ((Tq H hu O m).v i) ((Tq H hu O m).v (i + 1)) =
      Φ (Op l γ O u) (Qp c l γ O u m) + Φ (Qp c l γ O u m) (Sp c l γ O u m) +
        Φ (Sp c l γ O u m) (Qp c l γ O u (m + 1)) + Φ (Qp c l γ O u (m + 1)) (Op l γ O u) := by
  rw [Fin.sum_univ_four]
  have e1 : (0 : Fin 4) + 1 = 1 := rfl
  have e2 : (1 : Fin 4) + 1 = 2 := rfl
  have e3 : (2 : Fin 4) + 1 = 3 := rfl
  have e4 : (3 : Fin 4) + 1 = 0 := rfl
  rw [e1, e2, e3, e4, Tq_v0 H hu O, Tq_v1 H hu O, Tq_v2 H hu O, Tq_v3 H hu O]
  rfl

end

end

end Erdos634.Draft.Wk64
