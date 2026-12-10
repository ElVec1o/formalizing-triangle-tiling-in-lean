import Erdos634.Draft.Wk51G

/-!
# Wk51H: frame coordinates and the open trapezoid `Tin H j` (DCG 19 Lemma 7, atom R5, coordinates)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
`fx V u z = <z - V, u>`, `fy V u z = <z - V, vv u>` are the coordinates in the (clockwise) orthonormal frame `(u, vv u)`; `fpt V u (fx z) (fy z) = z`.
`oriP` of frame points is `(y2 - y1)(X - x1) - (x2 - x1)(Y - y1)` (`oriP_fpt`).
`Tin H j` is the open trapezoid `T_{j+1}` (all four `oriP` of `trapB H j` positive, the hypothesis of `windP_trap_one`); `Tin_iff` gives its four inequalities in frame
coordinates with `c = cos gamma`, `s = sin gamma`, `h = l s`, `tau = b - 2 l c`:
(a) `s (X - j l c) - c (Y - j h) > 0` (left of the leg `P_j P_{j+1}`), (b) `Y < (j + 1) h`, (c) `-h (X - (j+1) l c - tau) - l c (Y - (j+1) h) > 0`, (d) `Y > j h`.
-/

namespace Erdos634.Draft.Wk51

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49 Erdos634.Draft.Wk50
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

/-- frame coordinates of a plane point -/
noncomputable def fx (V u z : Plane) : ℝ := ⟪z - V, u⟫
noncomputable def fy (V u z : Plane) : ℝ := ⟪z - V, vv u⟫

theorem fx_fpt {u : Plane} (hu : ‖u‖ = 1) (V : Plane) (x y : ℝ) : fx V u (fpt V u x y) = x := by
  unfold fx fpt
  have e : V + x • u + y • vv u - V = x • u + y • vv u := by abel
  have h := inner_comb hu x y 1 0
  simp only [one_smul, zero_smul, add_zero, mul_one, mul_zero] at h
  rw [e]; exact h

theorem fy_fpt {u : Plane} (hu : ‖u‖ = 1) (V : Plane) (x y : ℝ) : fy V u (fpt V u x y) = y := by
  unfold fy fpt
  have e : V + x • u + y • vv u - V = x • u + y • vv u := by abel
  have h := inner_comb hu x y 0 1
  simp only [one_smul, zero_smul, zero_add, mul_one, mul_zero, add_zero] at h
  rw [e]; exact h

theorem fpt_fco {u : Plane} (hu : ‖u‖ = 1) (V z : Plane) : fpt V u (fx V u z) (fy V u z) = z := by
  have h := norm_sq_eq u
  rw [hu] at h
  have h' : u 0 ^ 2 + u 1 ^ 2 = 1 := by linarith
  unfold fpt fx fy
  ext i; fin_cases i
  · simp [vv_0, vv_1, inner_eq]
    linear_combination (z 0 - V 0) * h'
  · simp [vv_0, vv_1, inner_eq]
    linear_combination (z 1 - V 1) * h'

theorem oriP_fpt (V u : Plane) (hu : ‖u‖ = 1) (x1 y1 x2 y2 x3 y3 : ℝ) :
    oriP (fpt V u x1 y1) (fpt V u x2 y2) (fpt V u x3 y3) = (y2 - y1) * (x3 - x1) - (x2 - x1) * (y3 - y1) := by
  rw [← cross2_fpt hu V x1 y1 x2 y2 x3 y3]
  unfold oriP cross2
  simp

theorem oriP_fco (V u : Plane) (hu : ‖u‖ = 1) (x1 y1 x2 y2 : ℝ) (z : Plane) :
    oriP (fpt V u x1 y1) (fpt V u x2 y2) z = (y2 - y1) * (fx V u z - x1) - (x2 - x1) * (fy V u z - y1) := by
  conv_lhs => rw [← fpt_fco hu V z]
  exact oriP_fpt V u hu x1 y1 x2 y2 _ _

section
variable {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m : ℕ}

/-- the open trapezoid `T_{j+1}` -/
def Tin (H : RedOK B y t m) (j : ℕ) : Set Plane :=
  {z | ∀ i, 0 < oriP ((trapB H j).v i) ((trapB H j).v (i + 1)) z}

/-- the length `l = |V_1 - V_0| / m` of a division step -/
noncomputable def ell (B : PolyA γ δ) (m : ℕ) : ℝ := ‖eB B‖ / m

theorem Tin_iff (H : RedOK B y t m) (j : ℕ) (z : Plane) :
    z ∈ Tin H j ↔
      0 < Real.sin γ * (fx (B.P.v 0) (uB B γ) z - j * ell B m * Real.cos γ) - Real.cos γ * (fy (B.P.v 0) (uB B γ) z - j * (ell B m * Real.sin γ)) ∧
      fy (B.P.v 0) (uB B γ) z < (j + 1) * (ell B m * Real.sin γ) ∧
      0 < -(ell B m * Real.sin γ) * (fx (B.P.v 0) (uB B γ) z - ((j + 1) * ell B m * Real.cos γ + (bq (ell B m) γ - 2 * ell B m * Real.cos γ))) -
        ell B m * Real.cos γ * (fy (B.P.v 0) (uB B γ) z - (j + 1) * (ell B m * Real.sin γ)) ∧
      j * (ell B m * Real.sin γ) < fy (B.P.v 0) (uB B γ) z := by
  have hu := uB_norm B
  have hℓ : 0 < ell B m := ell_pos H
  have hs := Real.sin_pos_of_pos_of_lt_pi H.std.1 (gamma_lt_pi H)
  have hB := bq_pos hℓ H.std.1 (gamma_lt_pi H)
  have ht := short_pos hℓ H.std.1 (gamma_lt_pi H)
  have hls : 0 < ell B m * Real.sin γ := mul_pos hℓ hs
  have hts : 0 < bq (ell B m) γ - 2 * ell B m * Real.cos γ := lt_of_lt_of_le hls ht
  have v0 : (trapB H j).v 0 = fpt (B.P.v 0) (uB B γ) (j * ell B m * Real.cos γ) (j * ell B m * Real.sin γ) := by
    rw [trapB_v0]; unfold zP fpt ell; rfl
  have v1 : (trapB H j).v 1 = fpt (B.P.v 0) (uB B γ) ((j + 1) * ell B m * Real.cos γ) ((j + 1) * ell B m * Real.sin γ) := by
    rw [trapB_v1]; unfold zP fpt ell; push_cast; rfl
  have v2 : (trapB H j).v 2 = fpt (B.P.v 0) (uB B γ) ((j + 1) * ell B m * Real.cos γ + bq (ell B m) γ - 2 * ell B m * Real.cos γ)
      ((j + 1) * ell B m * Real.sin γ) := by
    rw [trapB_v2]; unfold zW fpt ell; push_cast; rfl
  have v3 : (trapB H j).v 3 = fpt (B.P.v 0) (uB B γ) (j * ell B m * Real.cos γ + bq (ell B m) γ) (j * ell B m * Real.sin γ) := by
    rw [trapB_v3]; unfold zX fpt ell; rfl
  have e1 : (0 : Fin 4) + 1 = 1 := rfl
  have e2 : (1 : Fin 4) + 1 = 2 := rfl
  have e3 : (2 : Fin 4) + 1 = 3 := rfl
  have e4 : (3 : Fin 4) + 1 = 0 := rfl
  have hbq := bq_pos hℓ H.std.1 (gamma_lt_pi H)
  unfold Tin
  simp only [Set.mem_setOf_eq]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    rw [e1, v0, v1, oriP_fco _ _ hu] at h0
    rw [e2, v1, v2, oriP_fco _ _ hu] at h1
    rw [e3, v2, v3, oriP_fco _ _ hu] at h2
    rw [e4, v3, v0, oriP_fco _ _ hu] at h3
    have k0 : 0 < ell B m * (Real.sin γ * (fx (B.P.v 0) (uB B γ) z - j * ell B m * Real.cos γ) -
        Real.cos γ * (fy (B.P.v 0) (uB B γ) z - j * (ell B m * Real.sin γ))) := by
      have : ell B m * (Real.sin γ * (fx (B.P.v 0) (uB B γ) z - j * ell B m * Real.cos γ) -
        Real.cos γ * (fy (B.P.v 0) (uB B γ) z - j * (ell B m * Real.sin γ))) =
        ((j + 1) * ell B m * Real.sin γ - j * ell B m * Real.sin γ) * (fx (B.P.v 0) (uB B γ) z - j * ell B m * Real.cos γ) -
        (((j + 1) * ell B m * Real.cos γ) - j * ell B m * Real.cos γ) * (fy (B.P.v 0) (uB B γ) z - j * ell B m * Real.sin γ) := by ring
      rw [this]; exact h0
    have k1 : 0 < (bq (ell B m) γ - 2 * ell B m * Real.cos γ) * ((j + 1) * (ell B m * Real.sin γ) - fy (B.P.v 0) (uB B γ) z) := by
      have : (bq (ell B m) γ - 2 * ell B m * Real.cos γ) * ((j + 1) * (ell B m * Real.sin γ) - fy (B.P.v 0) (uB B γ) z) =
        ((j + 1) * ell B m * Real.sin γ - (j + 1) * ell B m * Real.sin γ) * (fx (B.P.v 0) (uB B γ) z - ((j + 1) * ell B m * Real.cos γ)) -
        (((j + 1) * ell B m * Real.cos γ + bq (ell B m) γ - 2 * ell B m * Real.cos γ) - ((j + 1) * ell B m * Real.cos γ)) *
          (fy (B.P.v 0) (uB B γ) z - (j + 1) * ell B m * Real.sin γ) := by ring
      rw [this]; exact h1
    have k3 : 0 < bq (ell B m) γ * (fy (B.P.v 0) (uB B γ) z - j * (ell B m * Real.sin γ)) := by
      have : bq (ell B m) γ * (fy (B.P.v 0) (uB B γ) z - j * (ell B m * Real.sin γ)) =
        (j * ell B m * Real.sin γ - j * ell B m * Real.sin γ) * (fx (B.P.v 0) (uB B γ) z - (j * ell B m * Real.cos γ + bq (ell B m) γ)) -
        ((j * ell B m * Real.cos γ) - (j * ell B m * Real.cos γ + bq (ell B m) γ)) * (fy (B.P.v 0) (uB B γ) z - j * ell B m * Real.sin γ) := by ring
      rw [this]; exact h3
    refine ⟨(mul_pos_iff_of_pos_left hℓ).mp k0, ?_, ?_, ?_⟩
    · have := (mul_pos_iff_of_pos_left hts).mp k1; linarith
    · linarith [h2]
    · have := (mul_pos_iff_of_pos_left hbq).mp k3; linarith
  · rintro ⟨ha, hb, hc, hd⟩ i
    fin_cases i
    · show 0 < oriP ((trapB H j).v 0) ((trapB H j).v (0 + 1)) z
      rw [e1, v0, v1, oriP_fco _ _ hu]
      have := mul_pos hℓ ha
      linarith [this]
    · show 0 < oriP ((trapB H j).v 1) ((trapB H j).v (1 + 1)) z
      rw [e2, v1, v2, oriP_fco _ _ hu]
      have := mul_pos hts (sub_pos.mpr hb)
      linarith [this]
    · show 0 < oriP ((trapB H j).v 2) ((trapB H j).v (2 + 1)) z
      rw [e3, v2, v3, oriP_fco _ _ hu]
      linarith [hc]
    · show 0 < oriP ((trapB H j).v 3) ((trapB H j).v (3 + 1)) z
      rw [e4, v3, v0, oriP_fco _ _ hu]
      have := mul_pos hbq (sub_pos.mpr hd)
      linarith [this]

end

end Erdos634.Draft.Wk51
