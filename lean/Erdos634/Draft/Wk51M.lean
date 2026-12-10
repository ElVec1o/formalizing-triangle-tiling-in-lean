import Erdos634.Draft.Wk51Ma

/-!
# Wk51M: `windP A = 1` on the open trapezoids (DCG 19 Lemma 7, atoms R5b-R5d: the strip is inside the region)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
**`windP_Tin_one`**: for the reduction `H : RedOK B y t m` (`N = M + 3`, `SmallOK B m M`) and `j < m`, every point of the open trapezoid `Tin H j` has `windP A z = 1`.
Proof: `Tin H j` is convex and misses the polygon (`Tin_notin_E`), so `windP A` is constant on it (`windP_const_convex`); the point `z_0` = midpoint of the leg `P_j P_{j+1}` moved by a small
`sigma` to the left of the side lies in `Tin H j` (`tin_point_arith`) and has winding number `1` (`left_one`, `W01_of_shoe_pos`, the jump lemma).  The print's "the `T_j` lie in the inner side
of `V_i V_{i+1}`" and "covered by `A`" (for the winding number) are this statement.
-/

namespace Erdos634.Draft.Wk51

open scoped Classical Fin.NatCast Topology Filter RealInnerProductSpace
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.LaczFormal.Thm21
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk23ConvexAngleBridge2 Erdos634.Draft.Wk25ShoeW01
open Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49 Erdos634.Draft.Wk50
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

section
variable {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m : ℕ}

theorem windP_Tin_one (H : RedOK B y t m) {M : ℕ} (hN : B.N = M + 3) (hS : SmallOK B m M) {j : ℕ} (hj : j < m) {z : Plane}
    (hz : z ∈ Tin H j) : windP B.P.v z = 1 := by
  have hu := uB_norm B
  have hs := Real.sin_pos_of_pos_of_lt_pi H.std.1 (gamma_lt_pi H)
  have hℓ : 0 < ell B m := ell_pos H
  have hinj := inj_gen B.P B.adm.ccw
  have hW := W01_of_shoe_pos B.P.three_le B.P hinj B.adm.ccw
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hjm : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
  have hL : 0 < ‖eB B‖ := norm_pos_iff.mpr (eB_ne B)
  have ht0 : 0 < ((2 * j + 1) / (2 * m) : ℝ) := by positivity
  have ht1 : ((2 * j + 1) / (2 * m) : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  obtain ⟨u', hu', hsu⟩ := left_one B.P.three_le B.P hinj hW (0 : Fin B.N) ht0 ht1
  set sp : ℝ := min (u' / 2) (Real.sin γ ^ 2 / (8 * m)) with hsp
  have hsp0 : 0 < sp := lt_min (by linarith) (by positivity)
  have hsp1 : sp < u' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hsp2 : sp ≤ Real.sin γ ^ 2 / (8 * m) := min_le_right _ _
  obtain ⟨hnE, hw1⟩ := hsu sp hsp0 hsp1
  rw [zero_add] at hnE hw1
  set z0 : Plane := B.P.v 0 + ((2 * j + 1) / (2 * m) : ℝ) • (B.P.v 1 - B.P.v 0) + sp • rot (B.P.v 1 - B.P.v 0) with hz0def
  have hdec : eB B = (‖eB B‖ * Real.cos γ) • uB B γ + (‖eB B‖ * Real.sin γ) • vv (uB B γ) := by
    have := e_decomp (eB_ne B) γ
    calc eB B = ‖eB B‖ • (Real.cos γ • uDir (eB B) γ + Real.sin γ • vv (uDir (eB B) γ)) := this
      _ = _ := by unfold uB; module
  have hrot : rot (B.P.v 1 - B.P.v 0) = (‖eB B‖ * Real.sin γ) • uB B γ - (‖eB B‖ * Real.cos γ) • vv (uB B γ) := by
    have he : B.P.v 1 - B.P.v 0 = eB B := rfl
    rw [he]
    conv_lhs => rw [hdec]
    exact rot_comb _ _ _
  have hz0fpt : z0 = fpt (B.P.v 0) (uB B γ) (((j : ℝ) + 1 / 2) * ell B m * Real.cos γ + (sp * ‖eB B‖) * Real.sin γ)
      (((j : ℝ) + 1 / 2) * ell B m * Real.sin γ - (sp * ‖eB B‖) * Real.cos γ) := by
    have he : B.P.v 1 - B.P.v 0 = eB B := rfl
    rw [hz0def, hrot]
    have e2 : (((2 * j + 1) / (2 * m) : ℝ) * ‖eB B‖) = ((j : ℝ) + 1 / 2) * (‖eB B‖ / m) := by field_simp
    have e3 : ((2 * j + 1) / (2 * m) : ℝ) • (B.P.v 1 - B.P.v 0) =
        ((((j : ℝ) + 1 / 2) * (‖eB B‖ / m)) * Real.cos γ) • uB B γ + ((((j : ℝ) + 1 / 2) * (‖eB B‖ / m)) * Real.sin γ) • vv (uB B γ) := by
      rw [he]
      conv_lhs => rw [hdec]
      rw [← e2]
      module
    rw [e3]
    unfold fpt ell
    module
  have hzTin : z0 ∈ Tin H j := by
    rw [Tin_iff, hz0fpt, fx_fpt hu, fy_fpt hu]
    have hsc : Real.sin γ ^ 2 + Real.cos γ ^ 2 = 1 := Real.sin_sq_add_cos_sq γ
    have hσ0 : 0 < sp * ‖eB B‖ := mul_pos hsp0 hL
    have hσ4 : 4 * (sp * ‖eB B‖) < ell B m * Real.sin γ ^ 2 := by
      have h1 : 4 * sp * m ≤ Real.sin γ ^ 2 / 2 := by
        have := mul_le_mul_of_nonneg_right hsp2 (by positivity : (0 : ℝ) ≤ 4 * m)
        calc 4 * sp * m = sp * (4 * m) := by ring
          _ ≤ Real.sin γ ^ 2 / (8 * m) * (4 * m) := this
          _ = Real.sin γ ^ 2 / 2 := by field_simp; ring
      have h2 : 0 < Real.sin γ ^ 2 := by positivity
      have h5 : 4 * sp * m < Real.sin γ ^ 2 := by linarith
      calc 4 * (sp * ‖eB B‖) = (4 * sp * m) * (‖eB B‖ / m) := by field_simp
        _ < Real.sin γ ^ 2 * (‖eB B‖ / m) := mul_lt_mul_of_pos_right h5 (div_pos hL hm0)
        _ = ell B m * Real.sin γ ^ 2 := by unfold ell; ring
    have := tin_point_arith (ell B m) (Real.sin γ) (Real.cos γ) (sp * ‖eB B‖) j hℓ hs (Real.sin_le_one γ) (Real.abs_cos_le_one γ) hsc hσ0 hσ4
    unfold bq
    exact this
  have hconst := windP_const_convex B.P.v (Tin_convex H j) (fun w hw => Tin_notin_E H hN hS hj hw) hz hzTin
  rw [hconst]
  exact hw1

end

end Erdos634.Draft.Wk51
