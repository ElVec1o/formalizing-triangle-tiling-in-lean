import Erdos634.Draft.Wk51B
import Erdos634.Draft.Wk50E7

/-!
# Wk51C: the trapezoids of the strip of a reduction, as polygons (DCG 19 Lemma 7, atoms R4b/R4c, data part)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
`trapB H j` is the trapezoid `T_{j+1}` of the print (`P_j, P_{j+1}, W_{j+1}, X_j`, a `ConvPoly 4`) for the reduction `H : RedOK B y t m` of the side `V_0 V_1`
(`V = V_0`, `u = uB B gamma`, `l = |V_1 - V_0| / m`).  `trapB_v0..v3` give its vertices, `windP_trapB` its winding sum as `SP z P_j P_{j+1} + EE j`,
`trapB_edges` its four edges, and `zP_zero`, `zP_m` the end points `P_0 = V_0`, `P_m = V_1`.
-/

namespace Erdos634.Draft.Wk51

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49 Erdos634.Draft.Wk50
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

section
variable {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m : ℕ}

theorem eB_ne (B : PolyA γ δ) : eB B ≠ 0 := by
  have := side_ne_B B 0
  rw [zero_add] at this
  exact sub_ne_zero.mpr this

theorem uB_norm (B : PolyA γ δ) : ‖uB B γ‖ = 1 := norm_uDir (eB_ne B) γ

theorem gamma_lt_pi (H : RedOK B y t m) : γ < Real.pi := by
  obtain ⟨hγ, hδ, hsum, _⟩ := H.std
  linarith

theorem ell_pos (H : RedOK B y t m) : 0 < ‖eB B‖ / m := by
  have hm : (0 : ℝ) < m := by exact_mod_cast H.hm
  exact div_pos (norm_pos_iff.mpr (eB_ne B)) hm

/-- the trapezoid `P_j, P_{j+1}, W_{j+1}, X_j` of the strip as a strictly convex quadrilateral -/
noncomputable def trapB (H : RedOK B y t m) (j : ℕ) : ConvPoly 4 :=
  trapQ (uB_norm B) (B.P.v 0) (ell_pos H) H.std.1 (gamma_lt_pi H) (j : ℝ)

theorem trapB_v0 (H : RedOK B y t m) (j : ℕ) : (trapB H j).v 0 = zP (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ j := by
  show fpt _ _ (trapX _ _ _ 0) (trapY _ _ _ 0) = _
  unfold fpt zP trapX trapY; simp

theorem trapB_v1 (H : RedOK B y t m) (j : ℕ) : (trapB H j).v 1 = zP (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ (j + 1) := by
  show fpt _ _ (trapX _ _ _ 1) (trapY _ _ _ 1) = _
  unfold fpt zP trapX trapY; simp

theorem trapB_v2 (H : RedOK B y t m) (j : ℕ) : (trapB H j).v 2 = zW (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ (j + 1) :=
  (trapQ_zig (uB_norm B) (B.P.v 0) (ell_pos H) H.std.1 (gamma_lt_pi H) j).1

theorem trapB_v3 (H : RedOK B y t m) (j : ℕ) : (trapB H j).v 3 = zX (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ j :=
  (trapQ_zig (uB_norm B) (B.P.v 0) (ell_pos H) H.std.1 (gamma_lt_pi H) j).2

theorem notin_edge {n : ℕ} [NeZero n] {f : Fin n → Plane} {z : Plane} (h : z ∉ edgeSetP f) (i : Fin n) :
    z ∉ segment ℝ (f i) (f (i + 1)) := fun hi => h (Set.mem_iUnion.mpr ⟨i, hi⟩)

theorem windP_trapB (H : RedOK B y t m) (j : ℕ) (z : Plane) :
    2 * Real.pi * windP (trapB H j).v z =
      SP z (zP (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ j) (zP (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ (j + 1)) +
        EE z (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ j := by
  rw [windP_eq_SP, Fin.sum_univ_four]
  have e1 : (0 : Fin 4) + 1 = 1 := rfl
  have e2 : (1 : Fin 4) + 1 = 2 := rfl
  have e3 : (2 : Fin 4) + 1 = 3 := rfl
  have e4 : (3 : Fin 4) + 1 = 0 := rfl
  rw [e1, e2, e3, e4, trapB_v0, trapB_v1, trapB_v2, trapB_v3]
  unfold EE
  ring

/-- the four edges of `T_{j+1}` -/
theorem trapB_edges (H : RedOK B y t m) (j : ℕ) {z : Plane} (hz : z ∉ edgeSetP (trapB H j).v) :
    z ∉ segment ℝ (zP (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ j) (zP (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ (j + 1)) ∧
    z ∉ segment ℝ (zP (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ (j + 1)) (zW (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ (j + 1)) ∧
    z ∉ segment ℝ (zW (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ (j + 1)) (zX (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ j) ∧
    z ∉ segment ℝ (zX (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ j) (zP (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ j) := by
  have e1 : (0 : Fin 4) + 1 = 1 := rfl
  have e2 : (1 : Fin 4) + 1 = 2 := rfl
  have e3 : (2 : Fin 4) + 1 = 3 := rfl
  have e4 : (3 : Fin 4) + 1 = 0 := rfl
  have a0 := notin_edge hz 0
  have a1 := notin_edge hz 1
  have a2 := notin_edge hz 2
  have a3 := notin_edge hz 3
  rw [e1, trapB_v0, trapB_v1] at a0
  rw [e2, trapB_v1, trapB_v2] at a1
  rw [e3, trapB_v2, trapB_v3] at a2
  rw [e4, trapB_v3, trapB_v0] at a3
  exact ⟨a0, a1, a2, a3⟩

theorem zP_zero (V u : Plane) (ℓ γ : ℝ) : zP V u ℓ γ 0 = V := by unfold zP; simp

/-- `P_m = V_1` -/
theorem zP_m (H : RedOK B y t m) : zP (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ m = B.P.v 1 := by
  have he := eB_ne B
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := H.hm; omega)
  have hd := e_decomp he γ
  have e : B.P.v 1 = B.P.v 0 + eB B := by unfold eB; abel
  have hc : (m : ℝ) * (‖eB B‖ / m) * Real.cos γ = ‖eB B‖ * Real.cos γ := by field_simp
  have hs : (m : ℝ) * (‖eB B‖ / m) * Real.sin γ = ‖eB B‖ * Real.sin γ := by field_simp
  have key : B.P.v 1 = B.P.v 0 + (‖eB B‖ * Real.cos γ) • uB B γ + (‖eB B‖ * Real.sin γ) • vv (uB B γ) := by
    conv_lhs => rw [e, hd]
    unfold uB; module
  unfold zP
  rw [hc, hs]
  exact key.symm

end

end Erdos634.Draft.Wk51
