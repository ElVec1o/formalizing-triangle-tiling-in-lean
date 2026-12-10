import Erdos634.Draft.Wk62D
import Erdos634.Draft.Wk53N
import Erdos634.Draft.Wk53C

/-!
# Wk62E: DCG 19 Theorem 3, Case I: choice of the side point `O` and of the size of the fan; the surgery loop exists (atom T3-3b, closing part)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case I ("a sufficiently small" copy of the fan, placed on a side).
**`fan_surgery_exists`** (atom T3-3b): for every counterclockwise `SimpleLoop n` (`0 < shoe`) and every `FanDat k gamma l c` there are a scale `s > 0`, a unit vector `u`, the midpoint `O` of the side `[v_{n-1}, v_0]`
(so `v_0 = O - d u`, `v_{n-1} = O + d u`), a clearance `rho0 > 0` of `O` from the edges `[v_j, v_{j+1}]`, `j + 2 <= n`, with the scaled fan inside `rho0` of `O`, its base `[-s b, s rho^k b]` inside the side,
and the simple loop `P'` on `v_0, ..., v_{n-1}, Q, o_k, ..., o_1, P_2` (`Wk61.extVL P (chainW ..)`).
-/

namespace Erdos634.Draft.Wk62

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk25Shoe (shoe)
open Erdos634.Draft.Wk61 Real FanDat

/-- the midpoint frame of a side: `v_0 = O - d u`, `v_{n-1} = O + d u` -/
theorem side_frame {n : ℕ} [NeZero n] (P : SimpleLoop n) (hs : 0 < shoe P.v) :
    ∃ (u O : Plane) (d : ℝ), ‖u‖ = 1 ∧ 0 < d ∧ vNP P n = fpt O u (-d) 0 ∧ vNP P (n - 1) = fpt O u d 0 := by
  obtain ⟨u, D, lam, hu, hD, hD', hvn, -, -⟩ := frame_data P hs
  refine ⟨u, fpt (vNP P 0) u (D / 2) 0, D / 2, hu, by positivity, ?_, ?_⟩
  · rw [vNP_n0]; unfold fpt; module
  · rw [hvn]; unfold fpt; module

theorem O_in_side {n : ℕ} [NeZero n] (P : SimpleLoop n) {u O : Plane} (hu : ‖u‖ = 1) {d : ℝ} (hd : 0 < d)
    (hv0 : vNP P n = fpt O u (-d) 0) (hvn : vNP P (n - 1) = fpt O u d 0) :
    O ∈ segment ℝ (vNP P (n - 1)) (vNP P n) ∧ O ≠ vNP P (n - 1) ∧ O ≠ vNP P n := by
  have hfx : fx O u O = 0 := by have := fx_fpt hu O 0 0; rwa [fpt_zero] at this
  refine ⟨?_, ?_, ?_⟩
  · have := side_pt u O (x := 0) hd (by simpa using hd.le)
    rw [fpt_zero] at this
    rw [hvn, hv0]; exact this
  · rw [hvn]; intro h
    have := congrArg (fun z => fx O u z) h
    simp only [fx_fpt hu, hfx] at this
    linarith
  · rw [hv0]; intro h
    have := congrArg (fun z => fx O u z) h
    simp only [fx_fpt hu, hfx] at this
    linarith

section
variable {n : ℕ} [NeZero n] {k : ℕ} {γ l c : ℝ}

theorem fan_surgery_exists (P : SimpleLoop n) (hs : 0 < shoe P.v) (h : FanDat k γ l c) (smax : ℝ) (hsmax : 0 < smax) :
    ∃ (s : ℝ) (hs0 : 0 < s) (u : Plane) (hu : ‖u‖ = 1) (O : Plane) (d ρ0 : ℝ), s ≤ smax ∧ 0 < d ∧ 0 < ρ0 ∧
      vNP P n = fpt O u (-d) 0 ∧ vNP P (n - 1) = fpt O u d 0 ∧
      bb (s * c) (s * l) γ < d ∧ rho (s * c) (s * l) γ ^ k * bb (s * c) (s * l) γ < d ∧
      (∀ j, j + 2 ≤ n → ∀ z ∈ segment ℝ (vNP P j) (vNP P (j + 1)), ρ0 ≤ ‖z - O‖) ∧ BB (s * c) (s * l) γ k < ρ0 ∧
      ∃ P' : SimpleLoop (n + k + 2), P'.v = fun j : Fin (n + k + 2) =>
        Erdos634.Draft.Wk61.extVL P (chainW (scaleFD h hs0) hu O) j.val := by
  obtain ⟨u, O, d, hu, hd, hv0, hvn⟩ := side_frame P hs
  obtain ⟨hOs, h1, h2⟩ := O_in_side P hu hd hv0 hvn
  obtain ⟨ρ0, hρ0, hρ⟩ := exists_clearance_at P hOs h1 h2
  set m := min ρ0 d with hm
  have hmpos : 0 < m := lt_min hρ0 hd
  have hB0 := BB_nonneg c l γ k
  set s0 := m / (2 * (BB c l γ k + 1)) with hs0def
  have hs0pos : 0 < s0 := by positivity
  set s := min s0 smax with hsdef
  have hs0 : 0 < s := lt_min hs0pos hsmax
  have hsle0 : s ≤ s0 := min_le_left _ _
  have hsB : s * BB c l γ k < m := by
    have : s0 * (BB c l γ k + 1) = m / 2 := by rw [hs0def]; field_simp
    nlinarith [mul_le_mul_of_nonneg_right hsle0 hB0]
  have hmρ : m ≤ ρ0 := min_le_left _ _
  have hmd : m ≤ d := min_le_right _ _
  have hh := scaleFD h hs0
  have hbs : bb (s * c) (s * l) γ = s * bb c l γ := bb_scale c l γ s
  have hrs : rho (s * c) (s * l) γ = rho c l γ := rho_scale c l γ hs0
  have hb1 : s * bb c l γ < d := by nlinarith [b_le_BB h, mul_le_mul_of_nonneg_left (b_le_BB h) hs0.le]
  have hb2 : rho c l γ ^ k * (s * bb c l γ) < d := by
    have := mul_le_mul_of_nonneg_left (rhob_le_BB h) hs0.le
    nlinarith
  have hBs : BB (s * c) (s * l) γ k < ρ0 := by rw [BB_scale c l γ hs0]; linarith
  refine ⟨s, hs0, u, hu, O, d, ρ0, min_le_right _ _, hd, hρ0, hv0, hvn, by rw [hbs]; exact hb1,
    by rw [hrs, hbs]; exact hb2, hρ, hBs, ?_⟩
  exact fan_surgery_loop P P.three_le hh hu O hd hv0 hvn (by rw [hbs]; exact hb1) (by rw [hrs, hbs]; exact hb2) hρ hBs

end

end Erdos634.Draft.Wk62
