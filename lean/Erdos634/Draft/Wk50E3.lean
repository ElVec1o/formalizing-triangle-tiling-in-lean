import Erdos634.Draft.Wk50E2

/-!
# Wk50E3: `frame_data`, the arms of the side `V_0 V_1` in the frame (DCG 19 Lemma 7, atoms R1/R3a/R3b glue)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
From `RedOK B y t m` (all four sign cases of the print at once, through `Wk50B2.frame_lemma`):
* `c1`: the interior angle at `U_1 = zX 0` is `delta` or `delta + pi`;
* `c2`: the interior angle at `U_2 = zW m` is `gamma` or `gamma + pi`;
* `c3`: `U_1 - V_{N-1} = rho0 (V_0 - V_{N-1})` with `rho0 > 0`;
* `c4`: `U_2 - V_2 = rho1 (V_1 - V_2)` with `rho1 > 0`.
-/

namespace Erdos634.Draft.Wk50

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49

/-- the unit direction of the bases of the trapezoids -/
noncomputable def uB {γ δ : ℝ} (B : PolyA γ δ) (γ' : ℝ) : Plane := uDir (eB B) γ'

theorem zW_eq_V1 (V0 V1 u : Plane) (ℓ γ : ℝ) (m : ℕ) (L : ℝ) (hmℓ : (m : ℝ) * ℓ = L)
    (hV1 : V1 = V0 + (L * Real.cos γ) • u + (L * Real.sin γ) • vv u) :
    zW V0 u ℓ γ m = V1 + (bq ℓ γ - 2 * ℓ * Real.cos γ) • u := by
  unfold zW
  have e1 : (m : ℝ) * ℓ * Real.cos γ = L * Real.cos γ := by rw [hmℓ]
  have e2 : (m : ℝ) * ℓ * Real.sin γ = L * Real.sin γ := by rw [hmℓ]
  rw [e1, e2, hV1]; module

theorem zX_zero (V0 u : Plane) (ℓ γ : ℝ) : zX V0 u ℓ γ 0 = V0 + bq ℓ γ • u := by
  unfold zX; simp

theorem frame_data {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m : ℕ} (H : RedOK B y t m) :
    (intAngle3 (B.P.v (0 - 1)) (zX (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ 0) (zW (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ 1) = δ ∨
      intAngle3 (B.P.v (0 - 1)) (zX (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ 0) (zW (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ 1) = δ + Real.pi) ∧
    (∀ j, j + 1 = m → intAngle3 (zX (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ j) (zW (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ m) (B.P.v (1 + 1)) = γ ∨
      intAngle3 (zX (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ j) (zW (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ m) (B.P.v (1 + 1)) = γ + Real.pi) ∧
    (∃ ρ : ℝ, 0 < ρ ∧ zX (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ 0 - B.P.v (0 - 1) = ρ • (B.P.v 0 - B.P.v (0 - 1))) ∧
    (∃ ρ : ℝ, 0 < ρ ∧ zW (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ m - B.P.v (1 + 1) = ρ • (B.P.v 1 - B.P.v (1 + 1))) := by
  obtain ⟨hγ, hδ, hsum, hne⟩ := H.std
  obtain ⟨c0, c1⟩ := cls_zero H.hcl
  have hγ1 : γ < Real.pi := by linarith
  set v := B.P.v with hv
  have hp : v (0 - 1) ≠ v 0 := by
    have := side_ne_B B (0 - 1)
    rw [sub_add_cancel] at this
    exact this.symm
  have h01 : v 1 ≠ v 0 := by
    have := side_ne_B B 0
    rwa [zero_add] at this
  have h12 : v (1 + 1) ≠ v 1 := side_ne_B B 1
  have e0 : intAngle v 0 = intAngle3 (v (0 - 1)) (v 0) (v 1) := by rw [intAngle_eq, zero_add]
  have e1 : intAngle v 1 = intAngle3 (v 0) (v 1) (v (1 + 1)) := by rw [intAngle_eq, sub_self]
  have a0 := ang_false c0
  have a1 := ang_true c1
  rw [e0] at a0
  rw [e1] at a1
  obtain ⟨FA, FB⟩ := frame_lemma hsum (v (0 - 1)) (v 0) (v 1) (v (1 + 1)) hp h01 h12 a0 a1
  have he : eB B ≠ 0 := sub_ne_zero.mpr h01
  have hL : 0 < ‖eB B‖ := norm_pos_iff.mpr he
  have hm : (0 : ℝ) < m := by exact_mod_cast H.hm
  have hℓ : 0 < ‖eB B‖ / m := div_pos hL hm
  have hmℓ : (m : ℝ) * (‖eB B‖ / m) = ‖eB B‖ := by field_simp
  have hu : ‖uB B γ‖ = 1 := norm_uDir he γ
  have hV1 : v 1 = v 0 + (‖eB B‖ * Real.cos γ) • uB B γ + (‖eB B‖ * Real.sin γ) • vv (uB B γ) := by
    have := e_decomp he γ
    have e : v 1 = v 0 + eB B := by unfold eB; abel
    conv_lhs => rw [e, this]
    unfold uB; module
  have hzW := zW_eq_V1 (v 0) (v 1) (uB B γ) (‖eB B‖ / m) γ m ‖eB B‖ hmℓ hV1
  set ℓ := ‖eB B‖ / m with hℓdef
  set u := uB B γ with hudef
  have huE : uDir (v 1 - v 0) γ = u := rfl
  simp only [huE] at FA FB
  have hbq := bq_pos hℓ hγ hγ1
  have hsh := short_pos hℓ hγ hγ1
  have hsin := Real.sin_pos_of_pos_of_lt_pi hγ hγ1
  have hz0 := zX_zero (v 0) u ℓ γ
  set lam : ℝ := ‖v 0 - v (0 - 1)‖ with hlam
  set mu : ℝ := ‖v (1 + 1) - v 1‖ with hmu
  have hlm : 0 < lam := norm_pos_iff.mpr (sub_ne_zero.mpr hp.symm)
  have hμ : 0 < mu := norm_pos_iff.mpr (sub_ne_zero.mpr h12)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- c1
    rcases FA with ⟨hA, harm⟩ | ⟨hA, harm⟩
    · have hbl : bq ℓ γ < lam := H.hb0 (by rw [e0]; exact hA)
      have hw : zX (v 0) u ℓ γ 0 - v (0 - 1) = (bq ℓ γ - lam) • u := by
        rw [hz0]
        have : v 0 + bq ℓ γ • u - v (0 - 1) = bq ℓ γ • u + (v 0 - v (0 - 1)) := by module
        rw [this, harm]; module
      exact Or.inl ((ang_U1 hu (v 0) (v (0 - 1)) hsum hℓ hγ hγ1 hw).1 (by linarith))
    · have hw : zX (v 0) u ℓ γ 0 - v (0 - 1) = (bq ℓ γ + lam) • u := by
        rw [hz0]
        have : v 0 + bq ℓ γ • u - v (0 - 1) = bq ℓ γ • u + (v 0 - v (0 - 1)) := by module
        rw [this, harm]; module
      have hpos : 0 < bq ℓ γ + lam := by positivity
      exact Or.inr ((ang_U1 hu (v 0) (v (0 - 1)) hsum hℓ hγ hγ1 hw).2 hpos)
  · -- c2
    intro j hj
    rcases FB with ⟨hA, hf⟩ | ⟨hA, hf⟩
    · have hbl : bq ℓ γ - 2 * ℓ * Real.cos γ < mu := H.hb1 (by rw [e1]; exact hA)
      have hV2 : v (1 + 1) = zW (v 0) u ℓ γ (j + 1) + (mu - (bq ℓ γ - 2 * ℓ * Real.cos γ)) • u := by
        rw [hj, hzW]
        have : v (1 + 1) = v 1 + mu • u := sub_eq_iff_eq_add'.mp hf
        rw [this]; module
      rw [← hj]
      exact Or.inl ((ang_U2 hu (v 0) (v (1 + 1)) hℓ hγ hγ1 j hV2).1 (by linarith))
    · have hV2 : v (1 + 1) = zW (v 0) u ℓ γ (j + 1) + (-mu - (bq ℓ γ - 2 * ℓ * Real.cos γ)) • u := by
        rw [hj, hzW]
        have : v (1 + 1) = v 1 + (-mu) • u := sub_eq_iff_eq_add'.mp hf
        rw [this]; module
      rw [← hj]
      exact Or.inr ((ang_U2 hu (v 0) (v (1 + 1)) hℓ hγ hγ1 j hV2).2 (by nlinarith))
  · -- c3
    rcases FA with ⟨hA, harm⟩ | ⟨hA, harm⟩
    · have hbl : bq ℓ γ < lam := H.hb0 (by rw [e0]; exact hA)
      refine ⟨(lam - bq ℓ γ) / lam, div_pos (by linarith) hlm, ?_⟩
      rw [hz0]
      have : v 0 + bq ℓ γ • u - v (0 - 1) = bq ℓ γ • u + (v 0 - v (0 - 1)) := by module
      rw [this, harm]
      match_scalars <;> field_simp <;> ring
    · refine ⟨(bq ℓ γ + lam) / lam, div_pos (by linarith) hlm, ?_⟩
      rw [hz0]
      have : v 0 + bq ℓ γ • u - v (0 - 1) = bq ℓ γ • u + (v 0 - v (0 - 1)) := by module
      rw [this, harm]
      match_scalars <;> field_simp <;> ring
  · -- c4
    have e2 : v 1 - v (1 + 1) = -(v (1 + 1) - v 1) := by abel
    have e3 : zW (v 0) u ℓ γ m - v (1 + 1) = (bq ℓ γ - 2 * ℓ * Real.cos γ) • u - (v (1 + 1) - v 1) := by
      rw [hzW]; module
    rcases FB with ⟨hA, hf⟩ | ⟨hA, hf⟩
    · have hbl : bq ℓ γ - 2 * ℓ * Real.cos γ < mu := H.hb1 (by rw [e1]; exact hA)
      refine ⟨(mu - (bq ℓ γ - 2 * ℓ * Real.cos γ)) / mu, div_pos (by linarith) hμ, ?_⟩
      rw [e3, e2, hf]
      match_scalars <;> field_simp <;> ring
    · refine ⟨((bq ℓ γ - 2 * ℓ * Real.cos γ) + mu) / mu, div_pos (by nlinarith) hμ, ?_⟩
      rw [e3, e2, hf]
      match_scalars <;> field_simp <;> ring

end Erdos634.Draft.Wk50
