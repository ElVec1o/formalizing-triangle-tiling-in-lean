import Erdos634.Draft.Wk64I
import Erdos634.Draft.Wk62L

/-!
# Wk64J: DCG 19 Theorem 3, Case II: the interior angles of `A'` at the new vertices, in frame coordinates (atom T3-2c-e, part 1)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case II.
Frame coordinates (`fpt O u x y`, side on `y = 0`), `DD h gamma l c`, `K = 2h+1`, `lam_m = rho^m (c + rho l)`:
* `Sv_step_x/y`: `Sv (m+1) - Sv m = lam_m (-cos (m gamma), sin (m gamma))` (the top base of `T_{m+1}` and the leg of `T_{m+2}` are collinear);
* `Sv_sub_Qv_x/y`: `Sv m - Qv (m+1) = rho^m c (cos (m gamma), -sin (m gamma))`;
* the five corners of `A'` (interior angle of `intAngle3 pred V succ`, `A'` traversing the chain `w_0 = S_1, w_1 = Q_1, w_2 = Q_{K+1}, w_j = S_{K+2-j}, w_{K+1} = S_2`):
  `corner_S1 = gamma` (at `S_1`), `corner_Q1 = 2 pi - gamma` (`= 2 delta + gamma`), `corner_QK = gamma` (`= pi - (delta + pi) + pi...`, at `Q_{K+1}`),
  `corner_S = pi + gamma` (`= delta + 2 gamma`, at `S_3..S_K`; `m + 1 <= 2h - 1` with predecessor `S_{m+2}`, and `corner_Stop` with predecessor `Q_{K+1}`), `corner_S2 = gamma` (at `S_2`).
-/

namespace Erdos634.Draft.Wk64

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk61 Erdos634.Draft.Wk62 Erdos634.Draft.Wk63 Real FanDat

section
variable {h : ℕ} {c l γ : ℝ} (H : DD h γ l c)
include H

theorem Sv_step_x (m : ℕ) : (Sv c l γ (m + 1)).1 - (Sv c l γ m).1 = -(rho c l γ ^ m * (c + rho c l γ * l)) * Real.cos ((m : ℝ) * γ) := by
  have hrb := H.rho_b
  unfold Sv MX bb at *
  simp only
  have e1 : (m : ℝ) * γ = ((m : ℝ) + 1) * γ - γ := by ring
  have e2 : (((m + 1 : ℕ) : ℝ) + 1) * γ = ((m : ℝ) + 1) * γ + γ := by push_cast; ring
  have e3 : (((m + 1 : ℕ) : ℝ)) * γ = ((m : ℝ) + 1) * γ := by push_cast; ring
  rw [e2, e3, e1, Real.cos_sub, Real.cos_add, pow_succ]
  linear_combination (rho c l γ ^ m * Real.cos (((m : ℝ) + 1) * γ)) * hrb

theorem Sv_step_y (m : ℕ) : (Sv c l γ (m + 1)).2 - (Sv c l γ m).2 = rho c l γ ^ m * (c + rho c l γ * l) * Real.sin ((m : ℝ) * γ) := by
  have hrb := H.rho_b
  unfold Sv MY bb at *
  simp only
  have e1 : (m : ℝ) * γ = ((m : ℝ) + 1) * γ - γ := by ring
  have e2 : (((m + 1 : ℕ) : ℝ) + 1) * γ = ((m : ℝ) + 1) * γ + γ := by push_cast; ring
  have e3 : (((m + 1 : ℕ) : ℝ)) * γ = ((m : ℝ) + 1) * γ := by push_cast; ring
  rw [e2, e3, e1, Real.sin_sub, Real.sin_add, pow_succ]
  linear_combination (-(rho c l γ ^ m * Real.sin (((m : ℝ) + 1) * γ))) * hrb

theorem Sv_sub_Qv_x (m : ℕ) : (Sv c l γ m).1 - (Qv c l γ (m + 1)).1 = rho c l γ ^ m * c * Real.cos ((m : ℝ) * γ) := by
  have hrb := H.rho_b
  unfold Sv MX Qv
  simp only
  have e3 : (((m + 1 : ℕ) : ℝ)) * γ = ((m : ℝ) + 1) * γ := by push_cast; ring
  rw [e3, pow_succ]
  linear_combination (-(rho c l γ ^ m * Real.cos (((m : ℝ) + 1) * γ))) * hrb

theorem Sv_sub_Qv_y (m : ℕ) : (Sv c l γ m).2 - (Qv c l γ (m + 1)).2 = -(rho c l γ ^ m * c * Real.sin ((m : ℝ) * γ)) := by
  have hrb := H.rho_b
  unfold Sv MY Qv
  simp only
  have e3 : (((m + 1 : ℕ) : ℝ)) * γ = ((m : ℝ) + 1) * γ := by push_cast; ring
  rw [e3, pow_succ]
  linear_combination (rho c l γ ^ m * Real.sin (((m : ℝ) + 1) * γ)) * hrb

variable {u : Plane} (hu : ‖u‖ = 1) (O : Plane)
include hu

theorem corner_S1 {d : ℝ} (hd : (Sv c l γ 0).1 < d) :
    intAngle3 (fpt O u d 0) (fpt O u (Sv c l γ 0).1 (Sv c l γ 0).2) (fpt O u (Qv c l γ 0).1 (Qv c l γ 0).2) = γ := by
  have hg := H.gpos
  have hg1 := H.g_lt
  refine ang_dir hu O (s := d - (Sv c l γ 0).1) (t := l) (a := 0) (b := γ) (sub_pos.mpr hd) H.hl ?_ ?_ ?_ ?_ hg (by linarith [Real.pi_pos]) ?_ ?_
  · rw [Real.cos_zero]; ring
  · rw [Real.sin_zero, Sv0_y H]; ring
  · rw [Qv0_x H, Sv0_x H]; unfold bb; ring
  · rw [Qv0_y H, Sv0_y H]; ring
  · rw [zero_sub, Real.cos_neg]
  · rw [sub_zero]

theorem corner_Q1 :
    intAngle3 (fpt O u (Sv c l γ 0).1 (Sv c l γ 0).2) (fpt O u (Qv c l γ 0).1 (Qv c l γ 0).2)
      (fpt O u (Qv c l γ (2 * h + 1)).1 (Qv c l γ (2 * h + 1)).2) = 2 * Real.pi - γ := by
  have hg := H.gpos
  have hg1 := H.g_lt
  have hr := H.rho_lt_one
  have hr0 := H.rho_pos
  have hb := H.bb_pos
  have hp : rho c l γ ^ (2 * h + 1) < 1 := pow_lt_one₀ hr0.le hr (by omega)
  refine ang_dir hu O (s := l) (t := bb c l γ * (1 - rho c l γ ^ (2 * h + 1))) (a := γ + Real.pi) (b := Real.pi) H.hl
    (mul_pos hb (by linarith)) ?_ ?_ ?_ ?_ (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) ?_ ?_
  · rw [Real.cos_add_pi, Qv0_x H, Sv0_x H]; unfold bb; ring
  · rw [Real.sin_add_pi, Qv0_y H, Sv0_y H]; ring
  · rw [Real.cos_pi, QvK_x H, Qv0_x H]; ring
  · rw [Real.sin_pi, QvK_y H, Qv0_y H]; ring
  · rw [Real.cos_two_pi_sub, show γ + Real.pi - Real.pi = γ by ring]
  · rw [Real.sin_two_pi_sub, show Real.pi - (γ + Real.pi) = -γ by ring, Real.sin_neg]

theorem corner_QK :
    intAngle3 (fpt O u (Qv c l γ 0).1 (Qv c l γ 0).2) (fpt O u (Qv c l γ (2 * h + 1)).1 (Qv c l γ (2 * h + 1)).2)
      (fpt O u (Sv c l γ (2 * h)).1 (Sv c l γ (2 * h)).2) = γ := by
  have hg := H.gpos
  have hg1 := H.g_lt
  have hr := H.rho_lt_one
  have hr0 := H.rho_pos
  have hb := H.bb_pos
  have hc : 0 < c := lt_of_lt_of_le H.hl H.hcl
  have hp : rho c l γ ^ (2 * h + 1) < 1 := pow_lt_one₀ hr0.le hr (by omega)
  have ex := Sv_sub_Qv_x H (2 * h)
  have ey := Sv_sub_Qv_y H (2 * h)
  have e1 : ((2 * h : ℕ) : ℝ) * γ = 2 * Real.pi - γ := by push_cast; linarith [H.hγ']
  rw [e1, Real.cos_two_pi_sub] at ex
  rw [e1, Real.sin_two_pi_sub] at ey
  rw [show 2 * h + 1 = 2 * h + 1 from rfl] at ex ey
  refine ang_dir hu O (s := bb c l γ * (1 - rho c l γ ^ (2 * h + 1))) (t := rho c l γ ^ (2 * h) * c) (a := 0) (b := γ)
    (mul_pos hb (by linarith)) (by positivity) ?_ ?_ ?_ ?_ hg (by linarith [Real.pi_pos]) ?_ ?_
  · rw [Real.cos_zero, Qv0_x H, QvK_x H]; ring
  · rw [Real.sin_zero, Qv0_y H, QvK_y H]; ring
  · linarith
  · linarith
  · rw [zero_sub, Real.cos_neg]
  · rw [sub_zero]

theorem corner_S_core {M m : ℕ} (hM : M = m + 1) {Xp Yp s : ℝ} (hs : 0 < s)
    (hx : Xp - (Sv c l γ M).1 = s * Real.cos (Real.pi - (M : ℝ) * γ))
    (hy : Yp - (Sv c l γ M).2 = s * Real.sin (Real.pi - (M : ℝ) * γ)) :
    intAngle3 (fpt O u Xp Yp) (fpt O u (Sv c l γ M).1 (Sv c l γ M).2) (fpt O u (Sv c l γ m).1 (Sv c l γ m).2) =
      Real.pi + γ := by
  subst hM
  have hg := H.gpos
  have hg1 := H.g_lt
  have hr0 := H.rho_pos
  have hc : 0 < c := lt_of_lt_of_le H.hl H.hcl
  have ex := Sv_step_x H m
  have ey := Sv_step_y H m
  have e1 : ((m + 1 : ℕ) : ℝ) * γ = (m : ℝ) * γ + γ := by push_cast; ring
  have hlam : 0 < rho c l γ ^ m * (c + rho c l γ * l) := by have := H.hl; positivity
  refine ang_dir hu O (s := s) (t := rho c l γ ^ m * (c + rho c l γ * l)) (a := Real.pi - ((m + 1 : ℕ) : ℝ) * γ)
    (b := -((m : ℝ) * γ)) hs hlam hx hy ?_ ?_ (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) ?_ ?_
  · rw [Real.cos_neg]; linarith
  · rw [Real.sin_neg]; linarith
  · rw [show Real.pi - ((m + 1 : ℕ) : ℝ) * γ - -((m : ℝ) * γ) = Real.pi - γ by rw [e1]; ring, Real.cos_pi_sub,
      add_comm, Real.cos_add_pi]
  · rw [show -((m : ℝ) * γ) - (Real.pi - ((m + 1 : ℕ) : ℝ) * γ) = γ - Real.pi by rw [e1]; ring, Real.sin_sub_pi,
      add_comm, Real.sin_add_pi]

theorem corner_S {M : ℕ} (hM : 1 ≤ M) :
    intAngle3 (fpt O u (Sv c l γ (M + 1)).1 (Sv c l γ (M + 1)).2) (fpt O u (Sv c l γ M).1 (Sv c l γ M).2)
      (fpt O u (Sv c l γ (M - 1)).1 (Sv c l γ (M - 1)).2) = Real.pi + γ := by
  have hr0 := H.rho_pos
  have hc : 0 < c := lt_of_lt_of_le H.hl H.hcl
  have hlam : 0 < rho c l γ ^ M * (c + rho c l γ * l) := by have := H.hl; positivity
  have ex := Sv_step_x H M
  have ey := Sv_step_y H M
  exact corner_S_core H hu O (M := M) (m := M - 1) (by omega) (s := rho c l γ ^ M * (c + rho c l γ * l)) hlam
    (by rw [Real.cos_pi_sub]; linarith) (by rw [Real.sin_pi_sub]; linarith)

theorem corner_Stop :
    intAngle3 (fpt O u (Qv c l γ (2 * h + 1)).1 (Qv c l γ (2 * h + 1)).2) (fpt O u (Sv c l γ (2 * h)).1 (Sv c l γ (2 * h)).2)
      (fpt O u (Sv c l γ (2 * h - 1)).1 (Sv c l γ (2 * h - 1)).2) = Real.pi + γ := by
  have hh := H.hh
  have hr0 := H.rho_pos
  have hc : 0 < c := lt_of_lt_of_le H.hl H.hcl
  have ex := Sv_sub_Qv_x H (2 * h)
  have ey := Sv_sub_Qv_y H (2 * h)
  exact corner_S_core H hu O (M := 2 * h) (m := 2 * h - 1) (by omega) (s := rho c l γ ^ (2 * h) * c) (by positivity)
    (by rw [Real.cos_pi_sub]; linarith) (by rw [Real.sin_pi_sub]; linarith)

theorem corner_S2 {d : ℝ} (hd : -d < (Sv c l γ 1).1) :
    intAngle3 (fpt O u (Sv c l γ 2).1 (Sv c l γ 2).2) (fpt O u (Sv c l γ 1).1 (Sv c l γ 1).2) (fpt O u (-d) 0) = γ := by
  have hg := H.gpos
  have hg1 := H.g_lt
  have hr0 := H.rho_pos
  have hc : 0 < c := lt_of_lt_of_le H.hl H.hcl
  have ex := Sv_step_x H 1
  have ey := Sv_step_y H 1
  simp only [Nat.cast_one, one_mul, pow_one] at ex ey
  have hlam : 0 < rho c l γ * (c + rho c l γ * l) := by have := H.hl; positivity
  refine ang_dir hu O (s := rho c l γ * (c + rho c l γ * l)) (t := d + (Sv c l γ 1).1) (a := Real.pi - γ) (b := Real.pi)
    hlam (by linarith) ?_ ?_ ?_ ?_ hg (by linarith [Real.pi_pos]) ?_ ?_
  · rw [Real.cos_pi_sub]; linarith
  · rw [Real.sin_pi_sub]; linarith
  · rw [Real.cos_pi]; ring
  · rw [Real.sin_pi, Sv1_y H]; ring
  · rw [show Real.pi - γ - Real.pi = -γ by ring, Real.cos_neg]
  · rw [show Real.pi - (Real.pi - γ) = γ by ring]

end

end Erdos634.Draft.Wk64
