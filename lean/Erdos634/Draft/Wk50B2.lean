import Erdos634.Draft.Wk50B

/-!
# Wk50B2: the frame lemma (DCG 19 Lemma 7, atom R1, continued)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
See the header of `Wk50B`.  `uDir e gamma` is the unit vector `(cos gamma / |e|) e + (sin gamma / |e|) J e`: the direction `e` rotated counterclockwise by `gamma`.
-/

namespace Erdos634.Draft.Wk50

open scoped Classical RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48

/-- the direction `e` rotated by `gamma` (unit vector) -/
noncomputable def uDir (e : Plane) (γ : ℝ) : Plane := (Real.cos γ / ‖e‖) • e + (Real.sin γ / ‖e‖) • Jr e

theorem norm_uDir {e : Plane} (he : e ≠ 0) (γ : ℝ) : ‖uDir e γ‖ = 1 := by
  have hL : 0 < ‖e‖ := norm_pos_iff.mpr he
  have h : ‖uDir e γ‖ ^ 2 = 1 := by
    rw [norm_sq_eq]
    have hn := norm_sq_eq e
    simp only [uDir, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Jr_0, Jr_1]
    have := Real.cos_sq_add_sin_sq γ
    field_simp
    nlinarith [this, hn]
  have h0 := norm_nonneg (uDir e γ)
  nlinarith

theorem inner_uDir {e : Plane} (he : e ≠ 0) (γ : ℝ) : ⟪e, uDir e γ⟫ = ‖e‖ * Real.cos γ := by
  have hL : 0 < ‖e‖ := norm_pos_iff.mpr he
  unfold uDir
  rw [inner_add_right, inner_smul_right, inner_smul_right, inner_Jr_self, real_inner_self_eq_norm_sq]
  field_simp
  ring

theorem crs_uDir {e : Plane} (he : e ≠ 0) (γ : ℝ) : crs (uDir e γ) e = -(‖e‖ * Real.sin γ) := by
  have hL : 0 < ‖e‖ := norm_pos_iff.mpr he
  have hn := norm_sq_eq e
  unfold crs
  simp only [uDir, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Jr_0, Jr_1]
  field_simp
  rw [hn]; ring

/-- cosine and sine of the turn at a vertex of class 0 -/
theorem turn_vals0 {γ α : ℝ} (h : α = γ ∨ α = γ + Real.pi) :
    (α = γ ∧ Real.cos (Real.pi - α) = -Real.cos γ ∧ Real.sin (Real.pi - α) = Real.sin γ) ∨
    (α = γ + Real.pi ∧ Real.cos (Real.pi - α) = Real.cos γ ∧ Real.sin (Real.pi - α) = -Real.sin γ) := by
  rcases h with h | h
  · left; refine ⟨h, ?_, ?_⟩ <;> rw [h]
    · rw [Real.cos_pi_sub]
    · rw [Real.sin_pi_sub]
  · right
    have e : Real.pi - α = -γ := by rw [h]; ring
    refine ⟨h, ?_, ?_⟩ <;> rw [e]
    · rw [Real.cos_neg]
    · rw [Real.sin_neg]

/-- cosine and sine of the turn at a vertex of class 1 (with `gamma + delta = pi`) -/
theorem turn_vals1 {γ δ α : ℝ} (hsum : γ + δ = Real.pi) (h : α = δ ∨ α = δ + Real.pi) :
    (α = δ ∧ Real.cos (Real.pi - α) = Real.cos γ ∧ Real.sin (Real.pi - α) = Real.sin γ) ∨
    (α = δ + Real.pi ∧ Real.cos (Real.pi - α) = -Real.cos γ ∧ Real.sin (Real.pi - α) = -Real.sin γ) := by
  have hδ : δ = Real.pi - γ := by linarith
  rcases h with h | h
  · left
    have e : Real.pi - α = γ := by rw [h, hδ]; ring
    exact ⟨h, by rw [e], by rw [e]⟩
  · right
    have e : Real.pi - α = γ - Real.pi := by rw [h, hδ]; ring
    refine ⟨h, ?_, ?_⟩ <;> rw [e]
    · rw [Real.cos_sub_pi]
    · rw [Real.sin_sub_pi]

/-- **R1: the frame at the side.** -/
theorem frame_lemma {γ δ : ℝ} (hsum : γ + δ = Real.pi) (p V0 V1 V2 : Plane) (hp : p ≠ V0) (h01 : V1 ≠ V0) (h12 : V2 ≠ V1)
    (h0 : intAngle3 p V0 V1 = γ ∨ intAngle3 p V0 V1 = γ + Real.pi)
    (h1 : intAngle3 V0 V1 V2 = δ ∨ intAngle3 V0 V1 V2 = δ + Real.pi) :
    ((intAngle3 p V0 V1 = γ ∧ V0 - p = (-‖V0 - p‖) • uDir (V1 - V0) γ) ∨
      (intAngle3 p V0 V1 = γ + Real.pi ∧ V0 - p = ‖V0 - p‖ • uDir (V1 - V0) γ)) ∧
    ((intAngle3 V0 V1 V2 = δ ∧ V2 - V1 = ‖V2 - V1‖ • uDir (V1 - V0) γ) ∨
      (intAngle3 V0 V1 V2 = δ + Real.pi ∧ V2 - V1 = (-‖V2 - V1‖) • uDir (V1 - V0) γ)) := by
  have hL : 0 < ‖V1 - V0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h01)
  have hF : 0 < ‖V2 - V1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h12)
  have hA : 0 < ‖V0 - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hp))
  constructor
  · have vi := vec_turn_in p V0 V1 hp h01
    rcases turn_vals0 h0 with ⟨ha, hc, hs⟩ | ⟨ha, hc, hs⟩
    · left
      refine ⟨ha, vi.trans ?_⟩
      rw [hc, hs]; unfold uDir; module
    · right
      refine ⟨ha, vi.trans ?_⟩
      rw [hc, hs]; unfold uDir; module
  · have vo := vec_turn_out V0 V1 V2 (Ne.symm h01) h12
    rcases turn_vals1 hsum h1 with ⟨ha, hc, hs⟩ | ⟨ha, hc, hs⟩
    · left
      refine ⟨ha, vo.trans ?_⟩
      rw [hc, hs]; unfold uDir; module
    · right
      refine ⟨ha, vo.trans ?_⟩
      rw [hc, hs]; unfold uDir; module

end Erdos634.Draft.Wk50
