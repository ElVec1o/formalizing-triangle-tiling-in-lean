import Erdos634.Draft.Wk63C

/-!
# Wk63D: DCG 19 Theorem 3, Case II: the vertices of the spiral polygon `D` in a side frame and the values of the separating functionals (atom T3-2c, part 3)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case II.
Frame coordinates `(x, y)` with the side on `y = 0`, `D` above it, `ls = l sin gamma` the height of `P_3` (the centre of the spiral, at `(0, ls)`):
* `Sv m = (MX m, ls - MY m)` (`= S_{m+1}`, the vertices of the short bases; `Sv 0`, `Sv 1` lie on the side), `Qv m = (rho^m b cos (m gamma), ls - rho^m b sin (m gamma))` (the ends `Q_{m+1}` of the long bases; `Qv 0 = (b, ls)`, `Qv K = (rho^K b, ls)`, `K = 2h+1`);
* `vD h c l gamma i` (`0 <= i <= K+1`): `Sv (i+1)` for `i + 2 <= K`, `Qv K`, `Qv 0`, `Sv 0`: the ccw loop of `D` listed from `S_2` so that the base edge `[S_1, S_2]` is the last edge, as for the fan of Case I (`Wk62`);
* `gj j p = sin (j gamma) x + cos (j gamma) (y - ls)`: the functional through the centre along the ray `j`; `gS_ge`, `gS_lt`, `gQ_ge`, `gQ_lt`: `gj j (Sv m) = - rho^m SV (m - j)` etc. (with the shift by `K` when `m < j`).
-/

namespace Erdos634.Draft.Wk63

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk61 Real FanDat

noncomputable def Sv (c l γ : ℝ) (m : ℕ) : ℝ × ℝ := (MX c l γ m, l * Real.sin γ - MY c l γ m)
noncomputable def Qv (c l γ : ℝ) (m : ℕ) : ℝ × ℝ :=
  (rho c l γ ^ m * bb c l γ * Real.cos ((m : ℝ) * γ), l * Real.sin γ - rho c l γ ^ m * bb c l γ * Real.sin ((m : ℝ) * γ))

noncomputable def vD (h : ℕ) (c l γ : ℝ) (i : ℕ) : ℝ × ℝ :=
  if i + 2 ≤ 2 * h + 1 then Sv c l γ (i + 1) else if i + 1 = 2 * h + 1 then Qv c l γ (2 * h + 1)
  else if i = 2 * h + 1 then Qv c l γ 0 else Sv c l γ 0

noncomputable def gj (l γ : ℝ) (j : ℕ) : ℝ → ℝ → ℝ :=
  lin (Real.sin ((j : ℝ) * γ)) (Real.cos ((j : ℝ) * γ)) (-(Real.cos ((j : ℝ) * γ) * (l * Real.sin γ)))

theorem gj_eq (l γ : ℝ) (j : ℕ) (x y : ℝ) : gj l γ j x y = Real.sin ((j : ℝ) * γ) * x + Real.cos ((j : ℝ) * γ) * (y - l * Real.sin γ) := by
  unfold gj lin; ring

theorem vD_S {h : ℕ} {c l γ : ℝ} {i : ℕ} (hi : i + 2 ≤ 2 * h + 1) : vD h c l γ i = Sv c l γ (i + 1) := by
  unfold vD; rw [if_pos hi]
theorem vD_QK {h : ℕ} {c l γ : ℝ} {i : ℕ} (hi : i + 1 = 2 * h + 1) : vD h c l γ i = Qv c l γ (2 * h + 1) := by
  unfold vD; rw [if_neg (by omega), if_pos hi]
theorem vD_Q0 {h : ℕ} {c l γ : ℝ} {i : ℕ} (hi : i = 2 * h + 1) : vD h c l γ i = Qv c l γ 0 := by
  unfold vD; rw [if_neg (by omega), if_neg (by omega), if_pos hi]
theorem vD_S0 {h : ℕ} {c l γ : ℝ} {i : ℕ} (hi : i = 2 * h + 2) : vD h c l γ i = Sv c l γ 0 := by
  unfold vD; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- the algebra: the functional at `rho^m (c e^{i m gamma} + l e^{i (m+1) gamma})` -/
theorem g_gen (c l γ ρ : ℝ) (a b : ℝ) :
    Real.sin b * (ρ * (c * Real.cos a + l * Real.cos (a + γ))) + Real.cos b * (-(ρ * (c * Real.sin a + l * Real.sin (a + γ))))
      = -(ρ * (c * Real.sin (a - b) + l * Real.sin (a + γ - b))) := by
  rw [Real.sin_sub, Real.sin_sub]
  ring

theorem gS_ge (c l γ : ℝ) {m j : ℕ} (hjm : j ≤ m) :
    gj l γ j (Sv c l γ m).1 (Sv c l γ m).2 = -(rho c l γ ^ m * DD.SV c l γ (m - j)) := by
  rw [gj_eq]
  unfold Sv MX MY DD.SV
  have := g_gen c l γ (rho c l γ ^ m) ((m : ℝ) * γ) ((j : ℝ) * γ)
  have e1 : (((m - j : ℕ) : ℝ)) * γ = (m : ℝ) * γ - (j : ℝ) * γ := by rw [Nat.cast_sub hjm]; ring
  have e2 : ((((m - j : ℕ) : ℝ)) + 1) * γ = (m : ℝ) * γ + γ - (j : ℝ) * γ := by rw [Nat.cast_sub hjm]; ring
  have e3 : ((m : ℝ) + 1) * γ = (m : ℝ) * γ + γ := by ring
  rw [e1, e2, e3]
  simp only [add_sub_cancel_right] at *
  linear_combination this

theorem gS_lt {h : ℕ} {c l γ : ℝ} (H : DD h γ l c) {m j : ℕ} (hmj : m < j) (hjK : j ≤ m + (2 * h + 1)) :
    gj l γ j (Sv c l γ m).1 (Sv c l γ m).2 = -(rho c l γ ^ m * DD.SV c l γ (m + (2 * h + 1) - j)) := by
  have hper := H.SV_per (m + (2 * h + 1) - j)
  have e : m + (2 * h + 1) - j + (2 * h + 1) = m + (2 * h + 1) - j + (2 * h + 1) := rfl
  rw [gj_eq]
  unfold Sv MX MY
  have := g_gen c l γ (rho c l γ ^ m) ((m : ℝ) * γ) ((j : ℝ) * γ)
  unfold DD.SV
  have e1 : ((m + (2 * h + 1) - j : ℕ) : ℝ) * γ = (m : ℝ) * γ - (j : ℝ) * γ + 2 * Real.pi := by
    rw [Nat.cast_sub hjK]; push_cast; linarith [H.hγ']
  have e2 : (((m + (2 * h + 1) - j : ℕ) : ℝ) + 1) * γ = (m : ℝ) * γ + γ - (j : ℝ) * γ + 2 * Real.pi := by
    rw [Nat.cast_sub hjK]; push_cast; linarith [H.hγ']
  have e3 : ((m : ℝ) + 1) * γ = (m : ℝ) * γ + γ := by ring
  rw [e1, e2, e3, Real.sin_add_two_pi, Real.sin_add_two_pi]
  linear_combination this

theorem g_genQ (ρ bq : ℝ) (a b : ℝ) :
    Real.sin b * (ρ * bq * Real.cos a) + Real.cos b * (-(ρ * bq * Real.sin a)) = -(ρ * bq * Real.sin (a - b)) := by
  rw [Real.sin_sub]; ring

theorem gQ_ge (c l γ : ℝ) {m j : ℕ} (hjm : j ≤ m) :
    gj l γ j (Qv c l γ m).1 (Qv c l γ m).2 = -(rho c l γ ^ m * bb c l γ * Real.sin (((m - j : ℕ) : ℝ) * γ)) := by
  rw [gj_eq]
  unfold Qv
  have := g_genQ (rho c l γ ^ m) (bb c l γ) ((m : ℝ) * γ) ((j : ℝ) * γ)
  have e1 : (((m - j : ℕ) : ℝ)) * γ = (m : ℝ) * γ - (j : ℝ) * γ := by rw [Nat.cast_sub hjm]; ring
  rw [e1]
  simp only [add_sub_cancel_right] at *
  linear_combination this

theorem gQ_lt {h : ℕ} {c l γ : ℝ} (H : DD h γ l c) {m j : ℕ} (hmj : m < j) (hjK : j ≤ m + (2 * h + 1)) :
    gj l γ j (Qv c l γ m).1 (Qv c l γ m).2 = -(rho c l γ ^ m * bb c l γ * Real.sin (((m + (2 * h + 1) - j : ℕ) : ℝ) * γ)) := by
  rw [gj_eq]
  unfold Qv
  have := g_genQ (rho c l γ ^ m) (bb c l γ) ((m : ℝ) * γ) ((j : ℝ) * γ)
  have e1 : ((m + (2 * h + 1) - j : ℕ) : ℝ) * γ = (m : ℝ) * γ - (j : ℝ) * γ + 2 * Real.pi := by
    rw [Nat.cast_sub hjK]; push_cast; linarith [H.hγ']
  rw [e1, Real.sin_add_two_pi]
  linear_combination this

end Erdos634.Draft.Wk63
