import Erdos634.Draft.Wk51O
import Erdos634.Draft.Wk48D

/-!
# Wk51Oa: `Tcar H j` is a symmetric trapezoid in the sense of `Wk38Trap`, and `TrapDec` of the strip (DCG 19 Lemma 7, atom R6)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
`trap_equiv`: the four non-strict inequalities of `Tcar_iff` are `trapCoords (cot gamma) b h` for the frame coordinates `(X - j l c, Y - j l s)` (`cot = c / s`).
`Tcar_eq_frImg`, `stripS` (a `Wk48D.StripData`: `O = V_0`, `u`, `v = vv u`, `c = cot gamma`, `b = bq`, `h = l sin gamma`), `Strip_eq`, `strip_dec : TrapDec gamma delta (Strip H) m`.
-/

namespace Erdos634.Draft.Wk51

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49 Erdos634.Draft.Wk50
open Erdos634.Draft.Wk38 (trapCoords frImg cotR TrapDec IsSymTrap)

theorem trap_equiv (ℓ s c b X Y j : ℝ) (hℓ : 0 < ℓ) (hs : 0 < s) :
    (0 ≤ s * (X - j * ℓ * c) - c * (Y - j * (ℓ * s)) ∧ Y ≤ (j + 1) * (ℓ * s) ∧
      0 ≤ -(ℓ * s) * (X - ((j + 1) * ℓ * c + (b - 2 * ℓ * c))) - ℓ * c * (Y - (j + 1) * (ℓ * s)) ∧ j * (ℓ * s) ≤ Y) ↔
    (0 ≤ Y - j * (ℓ * s) ∧ Y - j * (ℓ * s) ≤ ℓ * s ∧ (Y - j * (ℓ * s)) * (c / s) ≤ X - j * ℓ * c ∧
      X - j * ℓ * c ≤ b - (Y - j * (ℓ * s)) * (c / s)) := by
  have key : -(ℓ * s) * (X - ((j + 1) * ℓ * c + (b - 2 * ℓ * c))) - ℓ * c * (Y - (j + 1) * (ℓ * s)) =
      ℓ * (s * b - s * (X - j * ℓ * c) - c * (Y - j * (ℓ * s))) := by ring
  rw [key]
  have h1 : (Y - j * (ℓ * s)) * (c / s) ≤ X - j * ℓ * c ↔ 0 ≤ s * (X - j * ℓ * c) - c * (Y - j * (ℓ * s)) := by
    rw [mul_div_assoc', div_le_iff₀ hs]; constructor <;> intro h <;> nlinarith
  have h2 : X - j * ℓ * c ≤ b - (Y - j * (ℓ * s)) * (c / s) ↔ 0 ≤ ℓ * (s * b - s * (X - j * ℓ * c) - c * (Y - j * (ℓ * s))) := by
    have e : b - (Y - j * (ℓ * s)) * (c / s) - (X - j * ℓ * c) = (s * b - s * (X - j * ℓ * c) - c * (Y - j * (ℓ * s))) / s := by field_simp; ring
    rw [← sub_nonneg, e, le_div_iff₀ hs, zero_mul, mul_nonneg_iff_of_pos_left hℓ]
  rw [h1, h2]
  constructor
  · rintro ⟨ha, hb, hc, hd⟩; exact ⟨by linarith, by linarith, ha, hc⟩
  · rintro ⟨hd, hb, ha, hc⟩; exact ⟨ha, by linarith, hc, by linarith⟩
section
variable {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m : ℕ}

theorem Tcar_eq_frImg (H : RedOK B y t m) (j : ℕ) :
    Tcar H j = frImg (zP (B.P.v 0) (uB B γ) (ell B m) γ j) (uB B γ) (vv (uB B γ))
      (trapCoords (cotR γ) (bq (ell B m) γ) (ell B m * Real.sin γ)) := by
  have hu := uB_norm B
  have hℓ : 0 < ell B m := ell_pos H
  have hs := Real.sin_pos_of_pos_of_lt_pi H.std.1 (gamma_lt_pi H)
  ext z
  rw [Tcar_iff]
  have heq := trap_equiv (ell B m) (Real.sin γ) (Real.cos γ) (bq (ell B m) γ) (fx (B.P.v 0) (uB B γ) z) (fy (B.P.v 0) (uB B γ) z) j hℓ hs
  rw [heq]
  constructor
  · intro h
    refine ⟨(fx (B.P.v 0) (uB B γ) z - j * ell B m * Real.cos γ, fy (B.P.v 0) (uB B γ) z - j * (ell B m * Real.sin γ)), h, ?_⟩
    conv_lhs => rw [← fpt_fco hu (B.P.v 0) z]
    unfold fpt zP
    module
  · rintro ⟨q, hq, hz⟩
    have hz' : z = fpt (B.P.v 0) (uB B γ) (j * ell B m * Real.cos γ + q.1) (j * (ell B m * Real.sin γ) + q.2) := by
      rw [hz]; unfold fpt zP; module
    rw [hz', fx_fpt hu, fy_fpt hu]
    obtain ⟨h0, h1, h2, h3⟩ := hq
    refine ⟨by linarith, by linarith, ?_, ?_⟩ <;> simp only [cotR] at * <;> nlinarith [h2, h3]

theorem vv_norm {u : Plane} (hu : ‖u‖ = 1) : ‖vv u‖ = 1 := by
  have h := norm_comb hu 0 1
  simp only [zero_smul, one_smul, zero_add] at h
  nlinarith [norm_nonneg (vv u)]

/-- the strip of the reduction as a `Wk48D.StripData` -/
noncomputable def stripS (H : RedOK B y t m) : StripData where
  O := B.P.v 0
  u := uB B γ
  v := vv (uB B γ)
  c := cotR γ
  b := bq (ell B m) γ
  h := ell B m * Real.sin γ
  hu := uB_norm B
  hv := vv_norm (uB_norm B)
  huv := inner_u_vv (uB_norm B)
  hh := mul_pos (ell_pos H) (Real.sin_pos_of_pos_of_lt_pi H.std.1 (gamma_lt_pi H))
  hb := bq_pos (ell_pos H) H.std.1 (gamma_lt_pi H)
  ht := by
    have hs := Real.sin_pos_of_pos_of_lt_pi H.std.1 (gamma_lt_pi H)
    have e : ell B m * Real.sin γ * cotR γ = ell B m * Real.cos γ := by unfold cotR; field_simp
    have hsh : ell B m * Real.sin γ ≤ bq (ell B m) γ - 2 * ell B m * Real.cos γ := short_pos (ell_pos H) H.std.1 (gamma_lt_pi H)
    have h2 : 0 < ell B m * Real.sin γ := mul_pos (ell_pos H) hs
    have e2 : 2 * (ell B m * Real.sin γ) * cotR γ = 2 * ell B m * Real.cos γ := by rw [mul_assoc, e]; ring
    show 0 < bq (ell B m) γ - 2 * (ell B m * Real.sin γ) * cotR γ
    rw [e2]; linarith

theorem Strip_eq (H : RedOK B y t m) : Strip H = (stripS H).strip m := by
  unfold Strip StripData.strip
  refine Set.iUnion₂_congr (fun j _ => ?_)
  rw [Tcar_eq_frImg]
  unfold StripData.T stripS StripData.d
  have hs := Real.sin_pos_of_pos_of_lt_pi H.std.1 (gamma_lt_pi H)
  have e : ell B m * Real.sin γ * cotR γ = ell B m * Real.cos γ := by unfold cotR; field_simp
  simp only [e]
  congr 1
  unfold zP
  module

theorem strip_dec (H : RedOK B y t m) : TrapDec γ δ (Strip H) m := by
  rw [Strip_eq]
  exact (stripS H).strip_trapDec γ δ (Or.inl rfl) m

end

end Erdos634.Draft.Wk51
