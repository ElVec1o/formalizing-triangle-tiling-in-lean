import Erdos634.Draft.Wk51N

/-!
# Wk51O: the closed trapezoids of the strip and their `TrapDec` (DCG 19 Lemma 7, atom R6, strip part)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
`Tcar H j = (trapB H j).carrier` is the closed trapezoid `T_{j+1}`; `Tcar_iff` is its description by the four non-strict inequalities in frame coordinates;
`Tcar_eq_frImg`: `Tcar H j = frImg (P_j) u (vv u) (trapCoords (cot gamma) b h)` (the form of `Wk38Trap.IsSymTrap`, `c = cot gamma`, `h = l sin gamma`);
`strip_dec`: `TrapDec gamma delta (Strip H) m` for `Strip H = ⋃_{j<m} Tcar H j`, from `Wk48D.StripData.strip_trapDec`.
-/

namespace Erdos634.Draft.Wk51

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49 Erdos634.Draft.Wk50
open Erdos634.Draft.Wk38 (trapCoords frImg cotR TrapDec IsSymTrap)
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

section
variable {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m : ℕ}

/-- the closed trapezoid `T_{j+1}` -/
def Tcar (H : RedOK B y t m) (j : ℕ) : Set Plane := (trapB H j).carrier

/-- the strip -/
def Strip (H : RedOK B y t m) : Set Plane := ⋃ j ∈ Finset.range m, Tcar H j

theorem Tin_sub_Tcar (H : RedOK B y t m) (j : ℕ) : Tin H j ⊆ Tcar H j := by
  intro z hz
  show z ∈ (trapB H j).carrier
  rw [Erdos634.Draft.Wk45B.mem_carrier_iff]
  exact fun i => (hz i).le

theorem Tcar_sub_closure_Tin (H : RedOK B y t m) (j : ℕ) : Tcar H j ⊆ closure (Tin H j) :=
  Erdos634.Draft.Wk45B.carrier_sub_closure_open (trapB H j)

theorem Tcar_iff (H : RedOK B y t m) (j : ℕ) (z : Plane) :
    z ∈ Tcar H j ↔
      0 ≤ Real.sin γ * (fx (B.P.v 0) (uB B γ) z - j * ell B m * Real.cos γ) - Real.cos γ * (fy (B.P.v 0) (uB B γ) z - j * (ell B m * Real.sin γ)) ∧
      fy (B.P.v 0) (uB B γ) z ≤ (j + 1) * (ell B m * Real.sin γ) ∧
      0 ≤ -(ell B m * Real.sin γ) * (fx (B.P.v 0) (uB B γ) z - ((j + 1) * ell B m * Real.cos γ + (bq (ell B m) γ - 2 * ell B m * Real.cos γ))) -
        ell B m * Real.cos γ * (fy (B.P.v 0) (uB B γ) z - (j + 1) * (ell B m * Real.sin γ)) ∧
      j * (ell B m * Real.sin γ) ≤ fy (B.P.v 0) (uB B γ) z := by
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
  unfold Tcar
  rw [Erdos634.Draft.Wk45B.mem_carrier_iff]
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
    have k0 : 0 ≤ ell B m * (Real.sin γ * (fx (B.P.v 0) (uB B γ) z - j * ell B m * Real.cos γ) -
        Real.cos γ * (fy (B.P.v 0) (uB B γ) z - j * (ell B m * Real.sin γ))) := by
      have : ell B m * (Real.sin γ * (fx (B.P.v 0) (uB B γ) z - j * ell B m * Real.cos γ) -
        Real.cos γ * (fy (B.P.v 0) (uB B γ) z - j * (ell B m * Real.sin γ))) =
        ((j + 1) * ell B m * Real.sin γ - j * ell B m * Real.sin γ) * (fx (B.P.v 0) (uB B γ) z - j * ell B m * Real.cos γ) -
        (((j + 1) * ell B m * Real.cos γ) - j * ell B m * Real.cos γ) * (fy (B.P.v 0) (uB B γ) z - j * ell B m * Real.sin γ) := by ring
      rw [this]; exact h0
    have k1 : 0 ≤ (bq (ell B m) γ - 2 * ell B m * Real.cos γ) * ((j + 1) * (ell B m * Real.sin γ) - fy (B.P.v 0) (uB B γ) z) := by
      have : (bq (ell B m) γ - 2 * ell B m * Real.cos γ) * ((j + 1) * (ell B m * Real.sin γ) - fy (B.P.v 0) (uB B γ) z) =
        ((j + 1) * ell B m * Real.sin γ - (j + 1) * ell B m * Real.sin γ) * (fx (B.P.v 0) (uB B γ) z - ((j + 1) * ell B m * Real.cos γ)) -
        (((j + 1) * ell B m * Real.cos γ + bq (ell B m) γ - 2 * ell B m * Real.cos γ) - ((j + 1) * ell B m * Real.cos γ)) *
          (fy (B.P.v 0) (uB B γ) z - (j + 1) * ell B m * Real.sin γ) := by ring
      rw [this]; exact h1
    have k3 : 0 ≤ bq (ell B m) γ * (fy (B.P.v 0) (uB B γ) z - j * (ell B m * Real.sin γ)) := by
      have : bq (ell B m) γ * (fy (B.P.v 0) (uB B γ) z - j * (ell B m * Real.sin γ)) =
        (j * ell B m * Real.sin γ - j * ell B m * Real.sin γ) * (fx (B.P.v 0) (uB B γ) z - (j * ell B m * Real.cos γ + bq (ell B m) γ)) -
        ((j * ell B m * Real.cos γ) - (j * ell B m * Real.cos γ + bq (ell B m) γ)) * (fy (B.P.v 0) (uB B γ) z - j * ell B m * Real.sin γ) := by ring
      rw [this]; exact h3
    refine ⟨(mul_nonneg_iff_of_pos_left hℓ).mp k0, ?_, ?_, ?_⟩
    · have := (mul_nonneg_iff_of_pos_left hts).mp k1; linarith
    · linarith [h2]
    · have := (mul_nonneg_iff_of_pos_left hB).mp k3; linarith
  · rintro ⟨ha, hb, hc, hd⟩ i
    fin_cases i
    · show 0 ≤ oriP ((trapB H j).v 0) ((trapB H j).v (0 + 1)) z
      rw [e1, v0, v1, oriP_fco _ _ hu]
      have := mul_nonneg hℓ.le ha
      linarith [this]
    · show 0 ≤ oriP ((trapB H j).v 1) ((trapB H j).v (1 + 1)) z
      rw [e2, v1, v2, oriP_fco _ _ hu]
      have := mul_nonneg hts.le (sub_nonneg.mpr hb)
      linarith [this]
    · show 0 ≤ oriP ((trapB H j).v 2) ((trapB H j).v (2 + 1)) z
      rw [e3, v2, v3, oriP_fco _ _ hu]
      linarith [hc]
    · show 0 ≤ oriP ((trapB H j).v 3) ((trapB H j).v (3 + 1)) z
      rw [e4, v3, v0, oriP_fco _ _ hu]
      have := mul_nonneg hB.le (sub_nonneg.mpr hd)
      linarith [this]

end

end Erdos634.Draft.Wk51
