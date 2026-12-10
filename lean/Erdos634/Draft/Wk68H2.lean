import Mathlib
import Erdos634.Draft.Wk68H

/-!
# Wk68H2: every side of the reduced polygon `newVF B m` is rational (item 15b, atom R5, part 3)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich, DCG 19 (1998) 411-425, Lemma 7; DCG 48 (2012) p. 334-335.

`ratSides_newVF`: for a reduction `H : RedOK B y t m` with `cos gamma = rc` rational and `RatSides u0 B.P.v`, `RatSides u0 (newVF B m)`.
The six kinds of sides: zig-zag legs (`l`), short bases (`2 l |cos gamma|`), the junction `W_m -> V_2`, the unchanged sides `V_i -> V_{i+1}` (`i >= 2`), and the closing side `V_{N-1} -> U_1`.
-/

namespace Erdos634.Draft.Wk68

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49
open Erdos634.Draft.Wk50 Erdos634.Draft.Wk68R50 Erdos634.Draft.Wk68R51 Erdos634.Draft.Wk68R52

set_option maxHeartbeats 1000000 in
theorem ratSides_newVF {γ δ u0 : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m : ℕ} (H : RedOK B y t m) {rc : ℚ}
    (hcos : Real.cos γ = rc) (hu0 : 0 < u0) (hr : RatSides u0 B.P.v) : RatSides u0 (newVF B m) := by
  obtain ⟨hγ, hδ, hsum, hne⟩ := H.std
  have hγ1 : γ < Real.pi := by linarith
  have h01 : B.P.v 1 ≠ B.P.v 0 := by
    have := side_ne_B B 0
    rwa [zero_add] at this
  have he : eB B ≠ 0 := sub_ne_zero.mpr h01
  have hu : ‖uB B γ‖ = 1 := norm_uDir he γ
  have hm1 : 1 ≤ m := H.hm
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  obtain ⟨qℓ, hqℓ⟩ := ell_rat (u0 := u0) (B := B) hr hm1
  have hℓ : 0 < ‖eB B‖ / (m : ℝ) := ell_pos H
  obtain ⟨⟨ε0, hε0, hA⟩, ⟨ε1, hε1, hBt⟩⟩ := tails_collinear H
  obtain ⟨qlam, hqlam⟩ := hr (0 - 1)
  rw [sub_add_cancel] at hqlam
  obtain ⟨qmu, hqmu⟩ := hr 1
  obtain ⟨e0q, he0q⟩ : ∃ e : ℚ, ε0 = e := by
    rcases hε0 with rfl | rfl
    · exact ⟨1, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
  obtain ⟨e1q, he1q⟩ : ∃ e : ℚ, ε1 = e := by
    rcases hε1 with rfl | rfl
    · exact ⟨1, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
  have hsc := Real.sin_sq_add_cos_sq γ
  have hbq : ∀ l : ℝ, bq l γ = 3 * l := fun l => rfl
  have hN4 := four_le B
  have hnn : nn B m = B.N - 2 + 2 * m := rfl
  have hmℓ : (m : ℝ) * (‖eB B‖ / (m : ℝ)) = ‖eB B‖ := by field_simp
  have hV1 : B.P.v 1 = B.P.v 0 + (‖eB B‖ * Real.cos γ) • uB B γ + (‖eB B‖ * Real.sin γ) • vv (uB B γ) := by
    have := e_decomp he γ
    have e : B.P.v 1 = B.P.v 0 + eB B := by unfold eB; abel
    conv_lhs => rw [e, this]
    unfold uB; module
  have hzW := zW_eq_V1 (B.P.v 0) (B.P.v 1) (uB B γ) (‖eB B‖ / (m : ℝ)) γ m ‖eB B‖ hmℓ hV1
  intro j
  have h2 : 2 ≤ nn B m := by have := nn_ge B m; omega
  have hv := fin_val_succ h2 j
  show ∃ q : ℚ, ‖newV B m (j + 1).val - newV B m j.val‖ = (q : ℝ) * u0
  rw [hv]
  obtain ⟨k, hk⟩ := j
  simp only
  have hk' : k < nn B m := hk
  rcases (by omega : k + 1 < 2 * m ∨ k + 1 = 2 * m ∨ (2 * m ≤ k ∧ k + 1 < nn B m) ∨ k + 1 = nn B m) with h | h | ⟨hm2, h⟩ | h
  · -- inside the zig-zag
    have hlt : k + 1 < nn B m := by omega
    have enx : nx (nn B m) k = k + 1 := by unfold nx; rw [if_pos hlt]
    rw [enx, newV_lt B h, newV_lt B (by omega : k < 2 * m)]
    obtain ⟨j', hj' | hj'⟩ := Nat.even_or_odd' k
    · subst hj'
      rw [zig_odd, zig_even, zW_succ_sub_zX, add_sub_cancel_left, norm_smul,
        norm_comb_eq2 hu _ _ 1 (by norm_num) (by nlinarith [hsc]), Real.norm_of_nonneg hℓ.le, mul_one]
      exact ⟨qℓ, hqℓ⟩
    · subst hj'
      rw [show 2 * j' + 1 + 1 = 2 * (j' + 1) by ring, zig_even, zig_odd, zX_sub_zW, add_sub_cancel_left, norm_smul, hu, mul_one,
        Real.norm_eq_abs]
      refine ⟨|2 * qℓ * rc|, ?_⟩
      have := abs_rat (u0 := u0) (x := 2 * (‖eB B‖ / (m : ℝ)) * Real.cos γ) (q := 2 * qℓ * rc) hu0 (by rw [hqℓ, hcos]; push_cast; ring)
      exact this
  · -- the junction W_m -> V_2
    have hlt : k + 1 < nn B m := by omega
    have enx : nx (nn B m) k = k + 1 := by unfold nx; rw [if_pos hlt]
    obtain ⟨j', hj'⟩ : ∃ j', m = j' + 1 := ⟨m - 1, by omega⟩
    have hkk : k = 2 * j' + 1 := by omega
    rw [enx, newV_ge B (by omega : 2 * m ≤ k + 1), newV_lt B (by omega : k < 2 * m), hkk, zig_odd]
    have hW : zW (B.P.v 0) (uB B γ) (‖eB B‖ / (m : ℝ)) γ (j' + 1) = B.P.v 1 + (bq (‖eB B‖ / (m : ℝ)) γ - 2 * (‖eB B‖ / (m : ℝ)) * Real.cos γ) • uB B γ := by
      rw [hj'] at hzW ⊢; exact hzW
    have hv2 : vN B (2 * j' + 1 + 1 + 2 - 2 * m) = B.P.v (1 + 1) := by
      have : 2 * j' + 1 + 1 + 2 - 2 * m = 2 := by omega
      rw [this]; unfold vN; rw [one_add_one_eq_two]; rfl
    rw [hv2, hW]
    have e : B.P.v (1 + 1) - (B.P.v 1 + (bq (‖eB B‖ / (m : ℝ)) γ - 2 * (‖eB B‖ / (m : ℝ)) * Real.cos γ) • uB B γ) =
        (ε1 * ‖B.P.v (1 + 1) - B.P.v 1‖ - (bq (‖eB B‖ / (m : ℝ)) γ - 2 * (‖eB B‖ / (m : ℝ)) * Real.cos γ)) • uB B γ := by
      calc B.P.v (1 + 1) - (B.P.v 1 + (bq (‖eB B‖ / (m : ℝ)) γ - 2 * (‖eB B‖ / (m : ℝ)) * Real.cos γ) • uB B γ)
          = (B.P.v (1 + 1) - B.P.v 1) - (bq (‖eB B‖ / (m : ℝ)) γ - 2 * (‖eB B‖ / (m : ℝ)) * Real.cos γ) • uB B γ := by abel
        _ = (ε1 * ‖B.P.v (1 + 1) - B.P.v 1‖) • uB B γ - (bq (‖eB B‖ / (m : ℝ)) γ - 2 * (‖eB B‖ / (m : ℝ)) * Real.cos γ) • uB B γ :=
          congrArg (fun x : Plane => x - (bq (‖eB B‖ / (m : ℝ)) γ - 2 * (‖eB B‖ / (m : ℝ)) * Real.cos γ) • uB B γ) hBt
        _ = _ := (sub_smul _ _ _).symm
    rw [e, norm_smul, hu, mul_one, Real.norm_eq_abs]
    refine ⟨|e1q * qmu - (3 * qℓ - 2 * qℓ * rc)|, ?_⟩
    apply abs_rat hu0
    rw [hbq, he1q, hqmu, hqℓ, hcos]; push_cast; ring
  · -- the unchanged sides
    have hlt : k + 1 < nn B m := h
    have enx : nx (nn B m) k = k + 1 := by unfold nx; rw [if_pos hlt]
    rw [enx, newV_ge B (by omega : 2 * m ≤ k + 1), newV_ge B hm2]
    rw [show k + 1 + 2 - 2 * m = (k + 2 - 2 * m) + 1 by omega]
    have := hr ((k + 2 - 2 * m : ℕ) : Fin B.N)
    unfold vN
    rw [Nat.cast_succ]
    exact this
  · -- the closing side V_{N-1} -> U_1
    have hnxe : nx (nn B m) k = 0 := by unfold nx; rw [if_neg (by omega)]
    have hm2 : 2 * m ≤ k := by omega
    rw [hnxe, newV_lt B (by omega : 0 < 2 * m), newV_ge B hm2]
    have hz0 : zig (B.P.v 0) (uB B γ) (‖eB B‖ / (m : ℝ)) γ 0 = zX (B.P.v 0) (uB B γ) (‖eB B‖ / (m : ℝ)) γ 0 := by
      have := zig_even (B.P.v 0) (uB B γ) (‖eB B‖ / (m : ℝ)) γ 0
      simpa using this
    have hvN : vN B (k + 2 - 2 * m) = B.P.v (0 - 1) := by
      have : k + 2 - 2 * m = B.N - 1 := by omega
      rw [this]; unfold vN
      congr 1
      have h1 : ((B.N - 1 : ℕ) : Fin B.N) + 1 = 0 := by
        rw [← Nat.cast_add_one, show B.N - 1 + 1 = B.N by omega, Fin.natCast_self]
      exact eq_sub_of_add_eq h1
    rw [hz0, hvN, zX_zero]
    have e : B.P.v 0 + bq (‖eB B‖ / (m : ℝ)) γ • uB B γ - B.P.v (0 - 1) =
        (ε0 * ‖B.P.v 0 - B.P.v (0 - 1)‖ + bq (‖eB B‖ / (m : ℝ)) γ) • uB B γ := by
      rw [add_smul, ← hA]; abel
    rw [e, norm_smul, hu, mul_one, Real.norm_eq_abs]
    refine ⟨|e0q * qlam + 3 * qℓ|, ?_⟩
    apply abs_rat hu0
    rw [hbq, he0q, hqlam, hqℓ]; push_cast; ring

end Erdos634.Draft.Wk68
