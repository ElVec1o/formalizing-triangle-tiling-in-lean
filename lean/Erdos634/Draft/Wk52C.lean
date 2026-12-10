import Erdos634.Draft.Wk52B

/-!
# Wk52C: the two tails of the reduced polygon (DCG 19 Lemma 7, atom R5s, part C)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
The tails are `e2 = [U_2, V_2]` (with `U_2 = zg (2m-1) = W_m`) and `e4 = [V_{N-1}, U_1]` (with `U_1 = zg 0 = X_0`).
* `seg_split`: if `U - P = rho (Q - P)`, `rho > 0`, then `[P, U] ⊆ [P, Q] ∪ [Q, U]` (collinear; covers `U` between `P, Q` and beyond `Q`).
* `E2_sub`, `E4_sub`: `e2 ⊆ [V_1, V_2] ∪ [V_1, U_2]`, `e4 ⊆ [V_{N-1}, V_0] ∪ [V_0, U_1]` (by `frame_data` c3, c4).
* `E2_fy`, `E4_fy`: `e2` lies on the line `Y = m h`, `e4` on the line `Y = 0` (`inner_V2`, `inner_Vn`).
-/

namespace Erdos634.Draft.Wk52

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49 Erdos634.Draft.Wk50
open Erdos634.Draft.Wk51
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

theorem seg_split {P Q U : Plane} {ρ : ℝ} (hρ : 0 < ρ) (h : U - P = ρ • (Q - P)) :
    segment ℝ P U ⊆ segment ℝ P Q ∪ segment ℝ Q U := by
  have hU : U = P + ρ • (Q - P) := by rw [← h]; abel
  subst hU
  intro z hz
  rw [segment_eq_image'] at hz
  obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hz
  by_cases hc : θ * ρ ≤ 1
  · left
    rw [segment_eq_image']
    refine ⟨θ * ρ, ⟨by positivity, hc⟩, ?_⟩
    simp only
    module
  · right
    push_neg at hc
    have hρ1 : 1 < ρ := by nlinarith
    have hne : ρ - 1 ≠ 0 := by linarith
    have hτ : (θ * ρ - 1) / (ρ - 1) * (ρ - 1) = θ * ρ - 1 := div_mul_cancel₀ _ hne
    rw [segment_eq_image']
    refine ⟨(θ * ρ - 1) / (ρ - 1), ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by nlinarith)⟩, ?_⟩
    simp only
    have e : P + ρ • (Q - P) - Q = (ρ - 1) • (Q - P) := by module
    rw [e, smul_smul, hτ]
    module

section
variable {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m : ℕ}

theorem zg_zero (B : PolyA γ δ) (m : ℕ) : zg B m 0 = zX (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ 0 := by
  unfold zg
  have := zig_even (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ 0
  simpa using this

theorem zg_last (B : PolyA γ δ) (hm : 1 ≤ m) : zg B m (2 * m - 1) = zW (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ m := by
  obtain ⟨q, hq⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  unfold zg
  rw [show 2 * m - 1 = 2 * q + 1 by omega, zig_odd, ← hq]

/-- `e2 ⊆ [V_1, V_2] ∪ [V_1, U_2]` -/
theorem E2_sub (H : RedOK B y t m) :
    segment ℝ (zg B m (2 * m - 1)) (B.P.v (1 + 1)) ⊆ segment ℝ (B.P.v 1) (B.P.v (1 + 1)) ∪ segment ℝ (B.P.v 1) (zg B m (2 * m - 1)) := by
  obtain ⟨ρ, hρ, hc4⟩ := (frame_data H).2.2.2
  rw [← zg_last B H.hm] at hc4
  have := seg_split hρ hc4
  rw [segment_symm ℝ (zg B m (2 * m - 1)) (B.P.v (1 + 1)), segment_symm ℝ (B.P.v 1) (B.P.v (1 + 1))]
  exact this

/-- `e4 ⊆ [V_{N-1}, V_0] ∪ [V_0, U_1]` -/
theorem E4_sub (H : RedOK B y t m) :
    segment ℝ (B.P.v (0 - 1)) (zg B m 0) ⊆ segment ℝ (B.P.v (0 - 1)) (B.P.v 0) ∪ segment ℝ (B.P.v 0) (zg B m 0) := by
  obtain ⟨ρ, hρ, hc3⟩ := (frame_data H).2.2.1
  rw [← zg_zero B m] at hc3
  exact seg_split hρ hc3

theorem hgt_last {ℓ γ' : ℝ} (hm : 1 ≤ m) : hgt ℓ γ' (2 * (m - 1) + 1) = m * (ℓ * Real.sin γ') := by
  rw [hgt_odd]; congr 1; rw [Nat.cast_sub hm]; push_cast; ring

theorem fy_V1 (H : RedOK B y t m) : fy (B.P.v 0) (uB B γ) (B.P.v 1) = m * (ell B m * Real.sin γ) := by
  rw [V1_fpt H, fy_fpt (uB_norm B)]; ring

theorem fy_V2 (H : RedOK B y t m) : fy (B.P.v 0) (uB B γ) (B.P.v (1 + 1)) = m * (ell B m * Real.sin γ) := by
  have h := inner_V2 H
  have e1 : fy (B.P.v 0) (uB B γ) (B.P.v (1 + 1)) = ⟪B.P.v (1 + 1), vv (uB B γ)⟫ - ⟪B.P.v 0, vv (uB B γ)⟫ := by
    unfold fy; rw [inner_sub_left]
  have e2 : fy (B.P.v 0) (uB B γ) (B.P.v 1) = ⟪B.P.v 1, vv (uB B γ)⟫ - ⟪B.P.v 0, vv (uB B γ)⟫ := by
    unfold fy; rw [inner_sub_left]
  rw [e1, ← h, ← e2]; exact fy_V1 H

theorem fy_Vn (H : RedOK B y t m) : fy (B.P.v 0) (uB B γ) (B.P.v (0 - 1)) = 0 := by
  have := inner_Vn H
  unfold fy
  rw [inner_sub_left, this]; ring

theorem E2_fy (H : RedOK B y t m) {p : Plane} (hp : p ∈ segment ℝ (zg B m (2 * m - 1)) (B.P.v (1 + 1))) :
    fy (B.P.v 0) (uB B γ) p = m * (ell B m * Real.sin γ) := by
  obtain ⟨θ, -, -, -, hy⟩ := frame_seg (uB_norm B) (B.P.v 0) hp
  have h1 : fy (B.P.v 0) (uB B γ) (zg B m (2 * m - 1)) = m * (ell B m * Real.sin γ) := by
    unfold zg
    rw [show 2 * m - 1 = 2 * (m - 1) + 1 by have := H.hm; omega, fy_zig (uB_norm B), hgt_last H.hm]
    rfl
  rw [hy, h1, fy_V2 H]; ring

theorem E4_fy (H : RedOK B y t m) {p : Plane} (hp : p ∈ segment ℝ (B.P.v (0 - 1)) (zg B m 0)) :
    fy (B.P.v 0) (uB B γ) p = 0 := by
  obtain ⟨θ, -, -, -, hy⟩ := frame_seg (uB_norm B) (B.P.v 0) hp
  have h1 : fy (B.P.v 0) (uB B γ) (zg B m 0) = 0 := by
    unfold zg
    rw [fy_zig (uB_norm B)]; unfold hgt; simp
  rw [hy, h1, fy_Vn H]; ring

end

end Erdos634.Draft.Wk52
