import Erdos634.Draft.Wk53M

/-!
# Wk53N: the frame at the deleted vertex and the choice of the trapezoid size (DCG 19 Lemma 8)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 8.
* `frame_data`: a counterclockwise `SimpleLoop` has at `v_0` a frame `(u, vv u)` with `v_{n-1} = v_0 + D u` and `v_1 = v_0 + lam (cos alpha u + sin alpha vv u)`, `alpha = intAngle v 0 < 2 pi`.
* `choose_params`: for `0 < D, rho, sh` and `0 < delta < pi` there are `a, c` with `TDat a c delta`, `a < D`, `a + 2c < rho` and `(2a - 2 c cos delta)(c sin delta) < sh`
  (the print's "small trapezoid": `a = min (D/2, rho/4, 1, sh/4)`, `c = a / (2 (|cos delta| + 1))`).
-/

namespace Erdos634.Draft.Wk53

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk50 Erdos634.Draft.Wk51
open Erdos634.Draft.Wk52 (nx fin_val_succ inj_simple)
open Erdos634.Draft.Wk25Shoe (shoe cc)

theorem frame_data {n : ℕ} [NeZero n] (P : SimpleLoop n) (hs : 0 < shoe P.v) :
    ∃ (u : Plane) (D lam : ℝ), ‖u‖ = 1 ∧ 0 < D ∧ 0 < lam ∧ vNP P (n - 1) = fpt (vNP P 0) u D 0 ∧
      vNP P 1 = fpt (vNP P 0) u (lam * Real.cos (intAngle P.v 0)) (lam * Real.sin (intAngle P.v 0)) ∧ intAngle P.v 0 < 2 * Real.pi := by
  have h3 := P.three_le
  have hp : vNP P (n - 1) ≠ vNP P 0 := vNP_pred_ne P hs
  have hq : vNP P 1 ≠ vNP P 0 := vNP_one_ne P hs
  set V := vNP P 0 with hV
  set D := ‖vNP P (n - 1) - V‖ with hDdef
  have hD : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
  set u : Plane := D⁻¹ • (vNP P (n - 1) - V) with hudef
  have hu : ‖u‖ = 1 := by
    rw [hudef, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hD.ne'
  have hpu : vNP P (n - 1) - V = D • u := by rw [hudef, smul_smul, mul_inv_cancel₀ hD.ne', one_smul]
  have hαeq : intAngle P.v 0 = intAngle3 (vNP P (n - 1)) V (vNP P 1) := by
    have h := intAngle_nat h3 (vNP P) 0
    rw [← vNP_eq_val P] at h
    rw [h]
    have e : nx n (0 : Fin n).val = 1 := by
      unfold nx; rw [Fin.val_zero, if_pos (by omega)]
    rw [e, Fin.val_zero, if_pos rfl]
  have hsf := succ_frame hu hD hpu hq
  refine ⟨u, D, ‖vNP P 1 - V‖, hu, hD, norm_pos_iff.mpr (sub_ne_zero.mpr hq), ?_, ?_, ?_⟩
  · have : vNP P (n - 1) = V + D • u := by rw [← hpu]; abel
    rw [this]; unfold fpt; simp
  · rw [hαeq]; exact eq_fpt hu V hsf.1 hsf.2
  · rw [hαeq]; exact intAngle3_lt_two_pi _ _ _ hp hq

theorem choose_params {D ρ sh δ : ℝ} (hD : 0 < D) (hρ : 0 < ρ) (hsh : 0 < sh) (hδ0 : 0 < δ) (hδ1 : δ < Real.pi) :
    ∃ a c : ℝ, TDat a c δ ∧ a < D ∧ a + 2 * c < ρ ∧ (2 * a - 2 * (c * Real.cos δ)) * (c * Real.sin δ) < sh := by
  set a := min (min (D / 2) (ρ / 4)) (min 1 (sh / 4)) with ha_def
  have ha : 0 < a := lt_min (lt_min (by linarith) (by linarith)) (lt_min one_pos (by linarith))
  have h1 : a ≤ D / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have h2 : a ≤ ρ / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have h3 : a ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have h4 : a ≤ sh / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hk1 : 1 ≤ |Real.cos δ| + 1 := by have := abs_nonneg (Real.cos δ); linarith
  set k := |Real.cos δ| + 1 with hk
  have hkpos : 0 < k := by linarith
  set c := a / (2 * k) with hc_def
  have hc : 0 < c := by positivity
  have hc2 : 2 * c * k = a := by rw [hc_def]; field_simp
  have hcle : c ≤ a / 2 := by nlinarith
  have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 hδ1
  have habs := le_abs_self (Real.cos δ)
  have hcos1 := Real.abs_cos_le_one δ
  have hsin1 := Real.sin_le_one δ
  have hct : 0 < a - 2 * c * Real.cos δ := by nlinarith
  refine ⟨a, c, ⟨ha, hc, hsin, hct⟩, by linarith, by linarith, ?_⟩
  have e1 : 2 * a - 2 * (c * Real.cos δ) ≤ 3 * a := by
    have : -(c * Real.cos δ) ≤ c := by
      have := neg_abs_le (Real.cos δ)
      nlinarith
    nlinarith
  have e0 : 0 ≤ 2 * a - 2 * (c * Real.cos δ) := by nlinarith
  have e2 : c * Real.sin δ ≤ a / 2 := by nlinarith
  have e3 : 0 ≤ c * Real.sin δ := by positivity
  nlinarith [mul_le_mul e1 e2 e3 (by linarith)]

end Erdos634.Draft.Wk53
