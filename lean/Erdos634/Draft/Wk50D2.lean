import Erdos634.Draft.Wk50D

/-!
# Wk50D2: the interior angles at the zig-zag vertices `X_j`, `U_1`, `U_2` (DCG 19 Lemma 7, atom R3a, continued)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
See the header of `Wk50D` for the statements (`ang_X`, `ang_U1`, `ang_U2`); `gamma + delta = pi`.
-/

namespace Erdos634.Draft.Wk50

open scoped Classical RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48

theorem trig_delta {γ δ : ℝ} (hsum : γ + δ = Real.pi) :
    Real.cos (Real.pi - (δ + Real.pi)) = -Real.cos γ ∧ Real.sin (Real.pi - (δ + Real.pi)) = -Real.sin γ ∧
    Real.cos (Real.pi - δ) = Real.cos γ ∧ Real.sin (Real.pi - δ) = Real.sin γ := by
  have hδ : δ = Real.pi - γ := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show Real.pi - (δ + Real.pi) = -δ by ring, Real.cos_neg, hδ, Real.cos_pi_sub]
  · rw [show Real.pi - (δ + Real.pi) = -δ by ring, Real.sin_neg, hδ, Real.sin_pi_sub]
  · rw [hδ]; congr 1; ring
  · rw [hδ]; congr 1; ring

/-- **R3a (X)**: the interior angle at `X_j` -/
theorem ang_X {u : Plane} (hu : ‖u‖ = 1) (V0 : Plane) {ℓ γ δ : ℝ} (hsum : γ + δ = Real.pi) (hℓ : 0 < ℓ) (hγ0 : 0 < γ) (hγ1 : γ < Real.pi) (j : ℕ) :
    (0 < Real.cos γ → intAngle3 (zW V0 u ℓ γ j) (zX V0 u ℓ γ j) (zW V0 u ℓ γ (j + 1)) = δ + Real.pi) ∧
    (Real.cos γ < 0 → intAngle3 (zW V0 u ℓ γ j) (zX V0 u ℓ γ j) (zW V0 u ℓ γ (j + 1)) = δ) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hγ0 hγ1
  have hδ0 : 0 < δ := by linarith
  have hδ1 : δ < Real.pi := by linarith
  obtain ⟨t1, t2, t3, t4⟩ := trig_delta hsum
  have hp : (-Real.cos γ) ^ 2 + Real.sin γ ^ 2 = 1 := by nlinarith [Real.cos_sq_add_sin_sq γ]
  have e2 : zW V0 u ℓ γ (j + 1) = zX V0 u ℓ γ j + ℓ • ((-Real.cos γ) • u + Real.sin γ • vv u) := zW_succ_sub_zX V0 u ℓ γ j
  constructor
  · intro hc
    have e1 : zX V0 u ℓ γ j - (2 * ℓ * Real.cos γ) • ((1 : ℝ) • u + (0 : ℝ) • vv u) = zW V0 u ℓ γ j := by
      rw [zX_sub_zW]; module
    have := corner_frame hu (zX V0 u ℓ γ j) (s := 2 * ℓ * Real.cos γ) (t := ℓ) (x1 := 1) (y1 := 0)
      (x2 := -Real.cos γ) (y2 := Real.sin γ) (α := δ + Real.pi) (by positivity) hℓ (by norm_num) hp (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by rw [t1]; ring) (by rw [t2]; ring)
    rw [e1, ← e2] at this
    exact this
  · intro hc
    have e1 : zX V0 u ℓ γ j - (-(2 * ℓ * Real.cos γ)) • ((-1 : ℝ) • u + (0 : ℝ) • vv u) = zW V0 u ℓ γ j := by
      rw [zX_sub_zW]; module
    have := corner_frame hu (zX V0 u ℓ γ j) (s := -(2 * ℓ * Real.cos γ)) (t := ℓ) (x1 := -1) (y1 := 0)
      (x2 := -Real.cos γ) (y2 := Real.sin γ) (α := δ) (by nlinarith) hℓ (by norm_num) hp hδ0 (by linarith [Real.pi_pos])
      (by rw [t3]; ring) (by rw [t4]; ring)
    rw [e1, ← e2] at this
    exact this

/-- **R3a (U_1)**: the interior angle at `U_1 = X_0`; the arm `p` satisfies `U_1 - p = w u` -/
theorem ang_U1 {u : Plane} (hu : ‖u‖ = 1) (V0 p : Plane) {ℓ γ δ w : ℝ} (hsum : γ + δ = Real.pi) (hℓ : 0 < ℓ) (hγ0 : 0 < γ) (hγ1 : γ < Real.pi)
    (hw : zX V0 u ℓ γ 0 - p = w • u) :
    (w < 0 → intAngle3 p (zX V0 u ℓ γ 0) (zW V0 u ℓ γ 1) = δ) ∧ (0 < w → intAngle3 p (zX V0 u ℓ γ 0) (zW V0 u ℓ γ 1) = δ + Real.pi) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hγ0 hγ1
  have hδ0 : 0 < δ := by linarith
  have hδ1 : δ < Real.pi := by linarith
  obtain ⟨t1, t2, t3, t4⟩ := trig_delta hsum
  have hp : (-Real.cos γ) ^ 2 + Real.sin γ ^ 2 = 1 := by nlinarith [Real.cos_sq_add_sin_sq γ]
  have e2 : zW V0 u ℓ γ 1 = zX V0 u ℓ γ 0 + ℓ • ((-Real.cos γ) • u + Real.sin γ • vv u) := by
    have := zW_succ_sub_zX V0 u ℓ γ 0; simpa using this
  have hpw : p = zX V0 u ℓ γ 0 - w • u := by
    have := congrArg (fun z => zX V0 u ℓ γ 0 - z) hw; simpa using this
  constructor
  · intro hc
    have e1 : zX V0 u ℓ γ 0 - (-w) • ((-1 : ℝ) • u + (0 : ℝ) • vv u) = p := by rw [hpw]; module
    have := corner_frame hu (zX V0 u ℓ γ 0) (s := -w) (t := ℓ) (x1 := -1) (y1 := 0)
      (x2 := -Real.cos γ) (y2 := Real.sin γ) (α := δ) (by linarith) hℓ (by norm_num) hp hδ0 (by linarith [Real.pi_pos])
      (by rw [t3]; ring) (by rw [t4]; ring)
    rw [e1, ← e2] at this
    exact this
  · intro hc
    have e1 : zX V0 u ℓ γ 0 - w • ((1 : ℝ) • u + (0 : ℝ) • vv u) = p := by rw [hpw]; module
    have := corner_frame hu (zX V0 u ℓ γ 0) (s := w) (t := ℓ) (x1 := 1) (y1 := 0)
      (x2 := -Real.cos γ) (y2 := Real.sin γ) (α := δ + Real.pi) hc hℓ (by norm_num) hp (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by rw [t1]; ring) (by rw [t2]; ring)
    rw [e1, ← e2] at this
    exact this

/-- **R3a (U_2)**: the interior angle at `U_2 = W_{j+1}` (`j + 1 = m`); the next vertex satisfies `V2 = U_2 + w u` -/
theorem ang_U2 {u : Plane} (hu : ‖u‖ = 1) (V0 V2 : Plane) {ℓ γ w : ℝ} (hℓ : 0 < ℓ) (hγ0 : 0 < γ) (hγ1 : γ < Real.pi) (j : ℕ)
    (hw : V2 = zW V0 u ℓ γ (j + 1) + w • u) :
    (0 < w → intAngle3 (zX V0 u ℓ γ j) (zW V0 u ℓ γ (j + 1)) V2 = γ) ∧
    (w < 0 → intAngle3 (zX V0 u ℓ γ j) (zW V0 u ℓ γ (j + 1)) V2 = γ + Real.pi) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hγ0 hγ1
  have hp : (-Real.cos γ) ^ 2 + Real.sin γ ^ 2 = 1 := by nlinarith [Real.cos_sq_add_sin_sq γ]
  have e1 : zW V0 u ℓ γ (j + 1) - ℓ • ((-Real.cos γ) • u + Real.sin γ • vv u) = zX V0 u ℓ γ j := by
    rw [zW_succ_sub_zX]; abel
  constructor
  · intro hc
    have e2 : V2 = zW V0 u ℓ γ (j + 1) + w • ((1 : ℝ) • u + (0 : ℝ) • vv u) := by rw [hw]; module
    have := corner_frame hu (zW V0 u ℓ γ (j + 1)) (s := ℓ) (t := w) (x1 := -Real.cos γ) (y1 := Real.sin γ)
      (x2 := 1) (y2 := 0) (α := γ) hℓ hc hp (by norm_num) hγ0 (by linarith [Real.pi_pos])
      (by rw [Real.cos_pi_sub]; ring) (by rw [Real.sin_pi_sub]; ring)
    rw [e1, ← e2] at this
    exact this
  · intro hc
    have e2 : V2 = zW V0 u ℓ γ (j + 1) + (-w) • ((-1 : ℝ) • u + (0 : ℝ) • vv u) := by rw [hw]; module
    have := corner_frame hu (zW V0 u ℓ γ (j + 1)) (s := ℓ) (t := -w) (x1 := -Real.cos γ) (y1 := Real.sin γ)
      (x2 := -1) (y2 := 0) (α := γ + Real.pi) hℓ (by linarith) hp (by norm_num) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by rw [show Real.pi - (γ + Real.pi) = -γ by ring, Real.cos_neg]; ring) (by rw [show Real.pi - (γ + Real.pi) = -γ by ring, Real.sin_neg]; ring)
    rw [e1, ← e2] at this
    exact this

end Erdos634.Draft.Wk50
