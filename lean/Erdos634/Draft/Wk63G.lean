import Erdos634.Draft.Wk63F

/-!
# Wk63G: DCG 19 Theorem 3, Case II: heights of the vertices of `D` above the side, the base edge and `[Sv (K-1), Qv K]` against `[Qv 0, Sv 0]` (atom T3-2c, part 6)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case II.
* `Sv0_y`, `Sv1_y` (`y = 0`: the base `[S_1, S_2]` lies on the side), `Sv_y_pos` (`y > 0` for `2 <= m <= 2h`: `FF_lt_D`), `QvK_y`, `Qv0_y` (`y = ls > 0`), `MX_2h`;
* `sepBase`: any segment with both ends at positive height is disjoint from the base `[Sv 0, Sv 1]`;
* `sepQQ`: `[Sv (2h), Qv K]` and `[Qv 0, Sv 0]` are disjoint (the abscissa `c + l cos gamma` separates them: `rho < 1`, `l <= c`).
-/

namespace Erdos634.Draft.Wk63

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk61 Real FanDat

section
variable {h : ℕ} {c l γ : ℝ} (H : DD h γ l c)
include H

theorem MY_one : MY c l γ 1 = l * Real.sin γ := by
  have e : MY c l γ 1 = FF c l γ 1 := by unfold MY FF; push_cast; ring
  rw [e]
  unfold FF
  have : (((1 : ℕ) : ℝ) + 1) * γ = 2 * γ := by norm_num
  rw [this]
  simp only [Nat.cast_one, one_mul, pow_one]
  rw [Real.sin_two_mul]
  have hb := H.rho_b
  unfold bb at hb
  have : rho c l γ * (l * (2 * Real.sin γ * Real.cos γ) + c * Real.sin γ) = (rho c l γ * (c + 2 * l * Real.cos γ)) * Real.sin γ := by ring
  rw [this, hb]

theorem Sv0_y : (Sv c l γ 0).2 = 0 := by unfold Sv; rw [MY_zero]; ring
theorem Sv1_y : (Sv c l γ 1).2 = 0 := by unfold Sv; rw [MY_one H]; ring
theorem Sv0_x : (Sv c l γ 0).1 = c + l * Real.cos γ := by unfold Sv; exact MX_zero c l γ

theorem Sv_y_pos {m : ℕ} (h1 : 2 ≤ m) (h2 : m ≤ 2 * h) : 0 < (Sv c l γ m).2 := by
  unfold Sv
  have := H.FF_lt_D h1 h2
  have e : MY c l γ m = FF c l γ m := by unfold MY FF; ring
  rw [e]; linarith

theorem QvK_y : (Qv c l γ (2 * h + 1)).2 = l * Real.sin γ := by
  unfold Qv; rw [H.sin_k]; ring

theorem Qv0_y : (Qv c l γ 0).2 = l * Real.sin γ := by unfold Qv; simp

theorem ls_pos : 0 < l * Real.sin γ := mul_pos H.hl H.sin_g

theorem QvK_x : (Qv c l γ (2 * h + 1)).1 = rho c l γ ^ (2 * h + 1) * bb c l γ := by
  unfold Qv
  have : Real.cos (((2 * h + 1 : ℕ) : ℝ) * γ) = 1 := by rw [H.hγ]; exact Real.cos_two_pi
  rw [this]; ring

theorem Qv0_x : (Qv c l γ 0).1 = bb c l γ := by unfold Qv; simp

theorem MX_2h : MX c l γ (2 * h) = rho c l γ ^ (2 * h) * (c * Real.cos γ + l) := by
  unfold MX
  have e1 : ((2 * h : ℕ) : ℝ) * γ = 2 * Real.pi - γ := by push_cast; linarith [H.hγ']
  have e2 : (((2 * h : ℕ) : ℝ) + 1) * γ = 2 * Real.pi := by push_cast; linarith [H.hγ']
  rw [e1, e2, Real.cos_two_pi_sub, Real.cos_two_pi]; ring

theorem sepBase {u : Plane} (hu : ‖u‖ = 1) (O : Plane) {x3 y3 x4 y4 : ℝ} (h3 : 0 < y3) (h4 : 0 < y4) :
    Disjoint (segment ℝ (pS O u c l γ 0) (pS O u c l γ 1)) (segment ℝ (fpt O u x3 y3) (fpt O u x4 y4)) := by
  have e0 : pS O u c l γ 0 = fpt O u (Sv c l γ 0).1 0 := by unfold pS; rw [Sv0_y H]
  have e1 : pS O u c l γ 1 = fpt O u (Sv c l γ 1).1 0 := by unfold pS; rw [Sv1_y H]
  rw [e0, e1]
  exact sep_disj (a := 0) (b := 1) (c0 := 0) hu O (by simp [lin]) (by simp [lin]) (by simpa [lin] using h3) (by simpa [lin] using h4)

theorem sepQQ {u : Plane} (hu : ‖u‖ = 1) (O : Plane) :
    Disjoint (segment ℝ (pS O u c l γ (2 * h)) (pQ O u c l γ (2 * h + 1))) (segment ℝ (pQ O u c l γ 0) (pS O u c l γ 0)) := by
  have hr0 := H.rho_pos
  have hr1 := H.rho_lt_one
  have hb := H.bb_pos
  have hcos := H.cos_pos'
  have hl := H.hl
  have hcl := H.hcl
  have hcpos : 0 < c := lt_of_lt_of_le hl hcl
  have hpow : rho c l γ ^ (2 * h) < 1 := pow_lt_one₀ hr0.le hr1 (by have := H.hh; omega)
  have hpowK : rho c l γ ^ (2 * h + 1) ≤ 1 := pow_le_one₀ hr0.le hr1.le
  have hcos1 : Real.cos γ ≤ 1 := Real.cos_le_one γ
  -- the abscissa functional `s - x`, `s = c + l cos gamma`
  have f1 : 0 < lin (-1) 0 (c + l * Real.cos γ) (Sv c l γ (2 * h)).1 (Sv c l γ (2 * h)).2 := by
    unfold lin Sv
    simp only
    rw [MX_2h H]
    have : 0 < c * Real.cos γ + l := by positivity
    nlinarith [mul_lt_mul_of_pos_right hpow this]
  have f2 : 0 < lin (-1) 0 (c + l * Real.cos γ) (Qv c l γ (2 * h + 1)).1 (Qv c l γ (2 * h + 1)).2 := by
    unfold lin
    rw [QvK_x H]
    have e : rho c l γ ^ (2 * h + 1) * bb c l γ = rho c l γ ^ (2 * h) * l := by
      rw [pow_succ, mul_assoc, H.rho_b]
    rw [e]
    have : rho c l γ ^ (2 * h) * l ≤ l := by nlinarith [pow_pos hr0 (2 * h)]
    nlinarith
  have g1 : lin (-1) 0 (c + l * Real.cos γ) (Qv c l γ 0).1 (Qv c l γ 0).2 ≤ 0 := by
    unfold lin
    rw [Qv0_x H]; unfold bb; nlinarith
  have g2 : lin (-1) 0 (c + l * Real.cos γ) (Sv c l γ 0).1 (Sv c l γ 0).2 ≤ 0 := by
    unfold lin; rw [Sv0_x H]; simp
  exact (sep_disj (a := -1) (b := 0) (c0 := c + l * Real.cos γ) hu O g1 g2 f1 f2).symm

end

end Erdos634.Draft.Wk63
