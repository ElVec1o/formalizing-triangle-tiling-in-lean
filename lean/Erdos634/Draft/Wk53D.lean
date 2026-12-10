import Erdos634.Draft.Wk53C

/-!
# Wk53D: the deleted trapezoid is an `IsSymTrap`, has winding numbers in `{0,1}`, and lies within `a + 2c` of `V`

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 8.
* `trapQ4_carrier_eq`: the carrier of `trapQ4` is `frImg V u (vv u) (trapCoords (cot d) a (c sin d))`.
* `isSymTrap_trapQ4`: for `d = delta` and any `gamma`, that set is an `IsSymTrap gamma delta` (`c = cot delta` is one of the two allowed slopes).
* `W01_trapQ4`, `windP_trapQ4_inside`, `windP_trapQ4_outside`.
* `T_within`: every point of the carrier is within `a + 2 c` of `V` (when `0 < c`, `0 < a`).
-/

namespace Erdos634.Draft.Wk53

open scoped Classical RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk50 Erdos634.Draft.Wk51
open Erdos634.Draft.Wk25W01Aux (W01)
open Erdos634.Draft.Wk38 (trapCoords frImg cotR TrapDec IsSymTrap)
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

theorem norm_vv' {u : Plane} (hu : ‖u‖ = 1) : ‖vv u‖ = 1 := by
  have h := norm_comb hu 0 1
  simp only [zero_smul, one_smul, zero_add, one_pow] at h
  have h0 := norm_nonneg (vv u)
  nlinarith

theorem inner_u_vv {u : Plane} (hu : ‖u‖ = 1) : ⟪u, vv u⟫ = 0 := by
  have h := inner_comb hu 1 0 0 1
  simp only [one_smul, zero_smul, add_zero, zero_add] at h
  rw [h]; ring

theorem trapQ4_carrier_eq {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {a c d : ℝ} (h : TDat a c d) :
    (trapQ4 hu V h).carrier = frImg V u (vv u) (trapCoords (cotR d) a (c * Real.sin d)) := by
  have hs := h.hs
  have key : ∀ y : ℝ, y * Real.cos d = y * cotR d * Real.sin d := by
    intro y; unfold cotR; field_simp
  ext z
  constructor
  · intro hz
    rw [trapQ4_carrier_iff hu V h] at hz
    obtain ⟨k0, k1, k2, k3⟩ := hz
    refine ⟨(fx V u z, fy V u z), ⟨k0, k1, ?_, ?_⟩, (fpt_fco hu V z).symm⟩
    · show fy V u z * cotR d ≤ fx V u z
      have : (fy V u z * cotR d) * Real.sin d ≤ fx V u z * Real.sin d := by rw [← key]; exact k2
      exact le_of_mul_le_mul_right this hs
    · show fx V u z ≤ a - fy V u z * cotR d
      have : fx V u z * Real.sin d ≤ (a - fy V u z * cotR d) * Real.sin d := by
        have := key (fy V u z)
        nlinarith
      exact le_of_mul_le_mul_right this hs
  · rintro ⟨q, ⟨q0, q1, q2, q3⟩, rfl⟩
    rw [trapQ4_carrier_iff hu V h]
    have hx : fx V u (V + q.1 • u + q.2 • vv u) = q.1 := fx_fpt hu V q.1 q.2
    have hy : fy V u (V + q.1 • u + q.2 • vv u) = q.2 := fy_fpt hu V q.1 q.2
    rw [hx, hy]
    refine ⟨q0, q1, ?_, ?_⟩
    · have := key q.2
      have h2 : q.2 * cotR d * Real.sin d ≤ q.1 * Real.sin d := mul_le_mul_of_nonneg_right q2 hs.le
      linarith
    · have := key q.2
      have h2 : q.1 * Real.sin d ≤ (a - q.2 * cotR d) * Real.sin d := mul_le_mul_of_nonneg_right q3 hs.le
      nlinarith

theorem isSymTrap_trapQ4 {γ δ : ℝ} {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {a c : ℝ} (h : TDat a c δ) :
    IsSymTrap γ δ (trapQ4 hu V h).carrier := by
  rw [trapQ4_carrier_eq hu V h]
  refine ⟨V, u, vv u, a, c * Real.sin δ, cotR δ, hu, norm_vv' hu, inner_u_vv hu, Or.inr rfl, mul_pos h.hc h.hs, h.ha, ?_, rfl⟩
  have : a - 2 * (c * Real.sin δ) * cotR δ = a - 2 * c * Real.cos δ := by
    have hs0 := h.hs.ne'
    unfold cotR; field_simp
  rw [this]; exact h.ht

theorem W01_trapQ4 {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {a c d : ℝ} (h : TDat a c d) : W01 (trapQ4 hu V h).v :=
  Erdos634.Draft.Wk25ShoeW01.W01_of_shoe_pos (trapQ4 hu V h).three_le (Erdos634.Draft.Wk45A.convLoop (trapQ4 hu V h))
    (Erdos634.Draft.Wk50.conv_inj (trapQ4 hu V h)) (Erdos634.Draft.Wk45A.shoe_pos (trapQ4 hu V h))

theorem windP_trapQ4_inside {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {a c d : ℝ} (h : TDat a c d) {z : Plane}
    (hc : z ∈ (trapQ4 hu V h).carrier) (hz : z ∉ edgeSetP (trapQ4 hu V h).v) : windP (trapQ4 hu V h).v z = 1 := by
  have hreg : z ∈ loopRegion (Erdos634.Draft.Wk45A.convLoop (trapQ4 hu V h)) := by
    rw [Erdos634.Draft.Wk45B.loopRegion_convLoop]; exact hc
  have hne : windP (trapQ4 hu V h).v z ≠ 0 := fun h0 =>
    Erdos634.Laczkovich.L1990NC3.not_mem_loopRegion_of_wind_zero (Erdos634.Draft.Wk45A.convLoop (trapQ4 hu V h)) hz h0 hreg
  rcases W01_trapQ4 hu V h z hz with h' | h'
  · exact absurd h' hne
  · exact h'

theorem windP_trapQ4_outside {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {a c d : ℝ} (h : TDat a c d) {z : Plane}
    (hz : z ∉ (trapQ4 hu V h).carrier) : windP (trapQ4 hu V h).v z = 0 :=
  Erdos634.Draft.Wk45B.windP_out (trapQ4 hu V h) z hz

theorem T_within {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {a c d : ℝ} (h : TDat a c d) {z : Plane}
    (hz : z ∈ (trapQ4 hu V h).carrier) : ‖z - V‖ ≤ a + 2 * c := by
  rw [trapQ4_carrier_iff hu V h] at hz
  obtain ⟨k0, k1, k2, k3⟩ := hz
  have hs := h.hs
  have hc := h.hc
  have ha := h.ha
  have hs1 := Real.sin_le_one d
  have hc1 := Real.abs_cos_le_one d
  have hcc : -1 ≤ Real.cos d ∧ Real.cos d ≤ 1 := ⟨(abs_le.mp hc1).1, (abs_le.mp hc1).2⟩
  have hfy : fy V u z ≤ c := by nlinarith
  -- bounds on fx
  have hx1 : -c ≤ fx V u z := by
    by_contra hlt
    push_neg at hlt
    have : fx V u z * Real.sin d < -c * Real.sin d := mul_lt_mul_of_pos_right hlt hs
    nlinarith [mul_nonneg k0 hs.le, mul_nonneg hc.le hs.le]
  have hx2 : fx V u z ≤ a + c := by
    by_contra hlt
    push_neg at hlt
    have : (a + c) * Real.sin d < fx V u z * Real.sin d := mul_lt_mul_of_pos_right hlt hs
    nlinarith [mul_nonneg k0 hs.le, mul_nonneg hc.le hs.le]
  have e : z - V = fx V u z • u + fy V u z • vv u := by
    have := fpt_fco hu V z
    unfold fpt at this
    have e2 : z - V = (V + fx V u z • u + fy V u z • vv u) - V := by rw [this]
    rw [e2]; abel
  rw [e]
  calc ‖fx V u z • u + fy V u z • vv u‖ ≤ ‖fx V u z • u‖ + ‖fy V u z • vv u‖ := norm_add_le _ _
    _ = |fx V u z| + |fy V u z| := by rw [norm_smul, norm_smul, hu, norm_vv' hu, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (a + c) + c := by
      have h1 : |fx V u z| ≤ a + c := abs_le.mpr ⟨by linarith, hx2⟩
      have h2 : |fy V u z| ≤ c := abs_le.mpr ⟨by linarith, hfy⟩
      linarith
    _ = a + 2 * c := by ring

end Erdos634.Draft.Wk53
