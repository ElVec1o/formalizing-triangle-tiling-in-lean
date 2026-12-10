import Erdos634.Draft.Wk50C

/-!
# Wk50D: the zig-zag and the interior angles at its vertices (DCG 19 Lemma 7, atoms R2 (vertices) and R3a)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
Frame: unit `u`, `vv u = - J u`, the leg `d = l (cos gamma u + sin gamma vv)` (`l = |V1 - V0| / m`), the left edge `L = l (- cos gamma u + sin gamma vv)`, the right edge
`R = 2 l cos gamma u`, `b = l (sin gamma + 2 |cos gamma|)`.  The zig-zag of the print is `U_1 = X_0, W_1, X_1, ..., X_{m-1}, W_m = U_2` with
`X_j = V0 + (j l cos gamma + b) u + j l sin gamma vv`, `W_j = X_j - 2 l cos gamma u` (`zX`, `zW`; `m` left edges and `m - 1` right edges).
Interior angles of the reduced polygon `A' = A - strip` at these vertices (`gamma + delta = pi`, `cos gamma != 0`):
* `ang_W`: at `W_j` (between `L` and `R`, `1 <= j <= m - 1`): `gamma` if `cos gamma > 0`, `gamma + pi` if `cos gamma < 0` (class 0);
* `ang_X`: at `X_j` (between `R` and `L`, `1 <= j <= m - 1`): `delta + pi` if `cos gamma > 0`, `delta` if `cos gamma < 0` (class 1);
* `ang_U1`: at `U_1` (arm `U_1 - p = w u`, then `L`): `delta` if `w < 0` (convex `V_0`), `delta + pi` if `w > 0` (reflex `V_0`) (class 1);
* `ang_U2`: at `U_2` (`L`, then `V2 - U_2 = w u`): `gamma` if `w > 0` (convex `V_1`), `gamma + pi` if `w < 0` (reflex `V_1`) (class 0).
These are the print's "the zig-zag has the 0-1 sequence 1,0,1,0,...,1,0".
-/

namespace Erdos634.Draft.Wk50

open scoped Classical RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48

/-- the long base of the strip -/
noncomputable def bq (ℓ γ : ℝ) : ℝ := ℓ * (Real.sin γ + 2 * |Real.cos γ|)

/-- the point `X_j = P_j + b u` of the zig-zag -/
noncomputable def zX (V0 u : Plane) (ℓ γ : ℝ) (j : ℕ) : Plane :=
  V0 + ((j : ℝ) * ℓ * Real.cos γ + bq ℓ γ) • u + ((j : ℝ) * ℓ * Real.sin γ) • vv u

/-- the point `W_j = P_j + (b - 2 l cos gamma) u` of the zig-zag -/
noncomputable def zW (V0 u : Plane) (ℓ γ : ℝ) (j : ℕ) : Plane :=
  V0 + ((j : ℝ) * ℓ * Real.cos γ + bq ℓ γ - 2 * ℓ * Real.cos γ) • u + ((j : ℝ) * ℓ * Real.sin γ) • vv u

theorem bq_pos {ℓ γ : ℝ} (hℓ : 0 < ℓ) (hγ0 : 0 < γ) (hγ1 : γ < Real.pi) : 0 < bq ℓ γ := by
  have := Real.sin_pos_of_pos_of_lt_pi hγ0 hγ1
  unfold bq; positivity

/-- the short base `b - 2 l cos gamma` is positive: `b - 2 l cos gamma >= l sin gamma` -/
theorem short_pos {ℓ γ : ℝ} (hℓ : 0 < ℓ) (hγ0 : 0 < γ) (hγ1 : γ < Real.pi) : ℓ * Real.sin γ ≤ bq ℓ γ - 2 * ℓ * Real.cos γ := by
  have := Real.sin_pos_of_pos_of_lt_pi hγ0 hγ1
  unfold bq
  have h : Real.cos γ ≤ |Real.cos γ| := le_abs_self _
  nlinarith

theorem zW_succ_sub_zX (V0 u : Plane) (ℓ γ : ℝ) (j : ℕ) :
    zW V0 u ℓ γ (j + 1) = zX V0 u ℓ γ j + ℓ • ((-Real.cos γ) • u + Real.sin γ • vv u) := by
  unfold zW zX; push_cast; module

theorem zX_sub_zW (V0 u : Plane) (ℓ γ : ℝ) (j : ℕ) :
    zX V0 u ℓ γ j = zW V0 u ℓ γ j + (2 * ℓ * Real.cos γ) • u := by
  unfold zW zX; module

theorem sg_cos {γ : ℝ} (h : Real.cos γ ≠ 0) :
    (0 < Real.cos γ ∧ |Real.cos γ| = Real.cos γ) ∨ (Real.cos γ < 0 ∧ |Real.cos γ| = -Real.cos γ) := by
  rcases lt_or_gt_of_ne h with h | h
  · right; exact ⟨h, abs_of_neg h⟩
  · left; exact ⟨h, abs_of_pos h⟩

/-- **R3a (W)**: the interior angle at `W_{j+1}` -/
theorem ang_W {u : Plane} (hu : ‖u‖ = 1) (V0 : Plane) {ℓ γ : ℝ} (hℓ : 0 < ℓ) (hγ0 : 0 < γ) (hγ1 : γ < Real.pi) (j : ℕ) :
    (0 < Real.cos γ → intAngle3 (zX V0 u ℓ γ j) (zW V0 u ℓ γ (j + 1)) (zX V0 u ℓ γ (j + 1)) = γ) ∧
    (Real.cos γ < 0 → intAngle3 (zX V0 u ℓ γ j) (zW V0 u ℓ γ (j + 1)) (zX V0 u ℓ γ (j + 1)) = γ + Real.pi) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hγ0 hγ1
  have e1 : zW V0 u ℓ γ (j + 1) - ℓ • ((-Real.cos γ) • u + Real.sin γ • vv u) = zX V0 u ℓ γ j := by
    rw [zW_succ_sub_zX]; abel
  have hp : (-Real.cos γ) ^ 2 + Real.sin γ ^ 2 = 1 := by nlinarith [Real.cos_sq_add_sin_sq γ]
  constructor
  · intro hc
    have e2 : zX V0 u ℓ γ (j + 1) = zW V0 u ℓ γ (j + 1) + (2 * ℓ * Real.cos γ) • ((1 : ℝ) • u + (0 : ℝ) • vv u) := by
      rw [zX_sub_zW]; module
    have := corner_frame hu (zW V0 u ℓ γ (j + 1)) (s := ℓ) (t := 2 * ℓ * Real.cos γ) (x1 := -Real.cos γ) (y1 := Real.sin γ)
      (x2 := 1) (y2 := 0) (α := γ) hℓ (by positivity) hp (by norm_num) hγ0 (by linarith [Real.pi_pos])
      (by rw [Real.cos_pi_sub]; ring) (by rw [Real.sin_pi_sub]; ring)
    rw [e1, ← e2] at this
    exact this
  · intro hc
    have e2 : zX V0 u ℓ γ (j + 1) = zW V0 u ℓ γ (j + 1) + (-(2 * ℓ * Real.cos γ)) • ((-1 : ℝ) • u + (0 : ℝ) • vv u) := by
      rw [zX_sub_zW]; module
    have := corner_frame hu (zW V0 u ℓ γ (j + 1)) (s := ℓ) (t := -(2 * ℓ * Real.cos γ)) (x1 := -Real.cos γ) (y1 := Real.sin γ)
      (x2 := -1) (y2 := 0) (α := γ + Real.pi) hℓ (by nlinarith) hp (by norm_num) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by rw [show Real.pi - (γ + Real.pi) = -γ by ring, Real.cos_neg]; ring) (by rw [show Real.pi - (γ + Real.pi) = -γ by ring, Real.sin_neg]; ring)
    rw [e1, ← e2] at this
    exact this

end Erdos634.Draft.Wk50
