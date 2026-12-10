import Erdos634.Draft.Wk51J

/-!
# Wk51K: `Tin H j` misses every edge of `A` (DCG 19 Lemma 7, atoms R5a-R5d, assembled)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
**`Tin_notin_E`**: for the reduction `H : RedOK B y t m` with `N = M + 3`, `SmallOK B m M` and `j < m`, the open trapezoid `Tin H j` meets no edge of the polygon `A = B`:
* the side `V_0 V_1`: it lies on the leg line `s (X - j l c) - c (Y - j h) = 0`, while `Tin H j` has `> 0` (inequality (a));
* the edge `V_{N-1} V_0`: `V_{N-1}` and `V_0` have the same `vv u`-coordinate (`coll_fy` from `frame_data`, `c3`), so the edge lies on `Y = 0`, while `Tin H j` has `Y > j h >= 0`;
* the edge `V_1 V_2`: lies on `Y = m h`, while `Tin H j` has `Y < (j + 1) h <= m h`;
* every other edge lies in `Kset`, and `Tin H j` is within `6 l` of the side (`Tin_near`), so `SmallOK` excludes it.
This replaces the wedge argument of the sub-atomization (R5c): the strip is bounded by lines parallel to the two adjacent edges, so no local analysis at `V_0`, `V_1` is needed.
-/

namespace Erdos634.Draft.Wk51

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49 Erdos634.Draft.Wk50
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

section
variable {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m : ℕ}

theorem V1_fpt (H : RedOK B y t m) :
    B.P.v 1 = fpt (B.P.v 0) (uB B γ) (m * ell B m * Real.cos γ) (m * ell B m * Real.sin γ) := (zP_m H).symm.trans (zP_fpt _ _ _ _ _)

/-- `V_{N-1}` and `V_0` have the same `vv u`-coordinate -/
theorem inner_Vn (H : RedOK B y t m) : ⟪B.P.v (0 - 1), vv (uB B γ)⟫ = ⟪B.P.v 0, vv (uB B γ)⟫ := by
  obtain ⟨ρ, hρ, hc3⟩ := (frame_data H).2.2.1
  have hτ : bq (‖eB B‖ / m) γ ≠ 0 := (bq_pos (ell_pos H) H.std.1 (gamma_lt_pi H)).ne'
  rw [zX_zero] at hc3
  exact (coll_fy (uB_norm B) hτ hc3).symm

/-- `V_1` and `V_2` have the same `vv u`-coordinate -/
theorem inner_V2 (H : RedOK B y t m) : ⟪B.P.v 1, vv (uB B γ)⟫ = ⟪B.P.v (1 + 1), vv (uB B γ)⟫ := by
  obtain ⟨ρ, hρ, hc4⟩ := (frame_data H).2.2.2
  have hτ : bq (‖eB B‖ / m) γ - 2 * (‖eB B‖ / m) * Real.cos γ ≠ 0 :=
    (lt_of_lt_of_le (mul_pos (ell_pos H) (Real.sin_pos_of_pos_of_lt_pi H.std.1 (gamma_lt_pi H)))
      (short_pos (ell_pos H) H.std.1 (gamma_lt_pi H))).ne'
  have hW : zW (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ m = B.P.v 1 + (bq (‖eB B‖ / m) γ - 2 * (‖eB B‖ / m) * Real.cos γ) • uB B γ := by
    rw [zW_eq, zP_m H]
  rw [hW] at hc4
  exact coll_fy (uB_norm B) hτ hc4

theorem Tin_notin_E (H : RedOK B y t m) {M : ℕ} (hN : B.N = M + 3) (hS : SmallOK B m M) {j : ℕ} (hj : j < m) {z : Plane}
    (hz : z ∈ Tin H j) : z ∉ edgeSetP B.P.v := by
  intro hE
  unfold edgeSetP at hE
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hE
  obtain ⟨ha, hb, hc, hd⟩ := (Tin_iff H j z).mp hz
  have hu := uB_norm B
  have hℓ : 0 < ell B m := ell_pos H
  have hs := Real.sin_pos_of_pos_of_lt_pi H.std.1 (gamma_lt_pi H)
  have hh : 0 < ell B m * Real.sin γ := mul_pos hℓ hs
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hjm : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
  rcases edge_cases B hN i with rfl | rfl | rfl | ⟨x, hx, rfl⟩
  · -- the side
    rw [zero_add] at hi
    rw [segment_eq_image'] at hi
    obtain ⟨θ, -, hzθ⟩ := hi
    simp only at hzθ
    have e : B.P.v 0 + θ • (B.P.v 1 - B.P.v 0) = fpt (B.P.v 0) (uB B γ) (θ * (m * ell B m * Real.cos γ)) (θ * (m * ell B m * Real.sin γ)) := by
      rw [V1_fpt H]; unfold fpt; module
    rw [← hzθ, e, fx_fpt hu, fy_fpt hu] at ha
    have : Real.sin γ * (θ * (m * ell B m * Real.cos γ) - j * ell B m * Real.cos γ) -
        Real.cos γ * (θ * (m * ell B m * Real.sin γ) - j * (ell B m * Real.sin γ)) = 0 := by ring
    linarith
  · -- the edge V_1 V_2
    have hz1 : ⟪z, vv (uB B γ)⟫ = ⟪B.P.v 1, vv (uB B γ)⟫ := inner_seg (vv (uB B γ)) (inner_V2 H) hi
    have e1 : fy (B.P.v 0) (uB B γ) z = ⟪z, vv (uB B γ)⟫ - ⟪B.P.v 0, vv (uB B γ)⟫ := by unfold fy; rw [inner_sub_left]
    have e2 : fy (B.P.v 0) (uB B γ) (B.P.v 1) = ⟪B.P.v 1, vv (uB B γ)⟫ - ⟪B.P.v 0, vv (uB B γ)⟫ := by unfold fy; rw [inner_sub_left]
    have e3 : fy (B.P.v 0) (uB B γ) (B.P.v 1) = m * ell B m * Real.sin γ := by rw [V1_fpt H, fy_fpt hu]
    have hfy : fy (B.P.v 0) (uB B γ) z = m * ell B m * Real.sin γ := by rw [e1, hz1, ← e2, e3]
    nlinarith [mul_le_mul_of_nonneg_right hjm hh.le]
  · -- the edge V_{N-1} V_0
    rw [sub_add_cancel] at hi
    have hz1 : ⟪z, vv (uB B γ)⟫ = ⟪B.P.v (0 - 1), vv (uB B γ)⟫ := inner_seg (vv (uB B γ)) (inner_Vn H) hi
    have e1 : fy (B.P.v 0) (uB B γ) z = ⟪z, vv (uB B γ)⟫ - ⟪B.P.v 0, vv (uB B γ)⟫ := by unfold fy; rw [inner_sub_left]
    have hfy : fy (B.P.v 0) (uB B γ) z = 0 := by rw [e1, hz1, inner_Vn H]; ring
    nlinarith [mul_nonneg hj0 hh.le]
  · -- the other edges
    have hK : z ∈ Kset B M := Set.mem_iUnion₂.mpr ⟨x, Finset.mem_range.mpr hx, by rw [vN_edge B hN hx]; exact hi⟩
    exact hS z (Tin_near H hj hz) hK

end

end Erdos634.Draft.Wk51
