import Erdos634.Draft.Wk51Ja

/-!
# Wk51J: `Tin H j` misses every edge of `A` (DCG 19 Lemma 7, atoms R5a-R5d, edge part)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
`Tin_near`: points of `Tin H j` are within `6 l` of the closed side.  `coll_fy`: two points `a`, `b` with `(a + tau u) - b = rho (a - b)`, `tau != 0`, have the same `vv u`-coordinate
(`V_{N-1}` and `V_0` on the line `Y = 0`; `V_1` and `V_2` on the line `Y = m h`).  `Tin_notin_E`: for `j < m` (and `SmallOK`) no edge of `A` meets `Tin H j`.
-/

namespace Erdos634.Draft.Wk51

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49 Erdos634.Draft.Wk50
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

theorem inner_u_vv {u : Plane} (hu : ‖u‖ = 1) : ⟪u, vv u⟫ = 0 := by
  have h := inner_comb hu 1 0 0 1
  simpa using h

theorem coll_fy {u : Plane} (hu : ‖u‖ = 1) {a b : Plane} {ρ τ : ℝ} (hτ : τ ≠ 0) (h : (a + τ • u) - b = ρ • (a - b)) :
    ⟪a, vv u⟫ = ⟪b, vv u⟫ := by
  have hρ : ρ ≠ 1 := by
    intro h1
    rw [h1, one_smul] at h
    have : τ • u = 0 := by
      have : (a + τ • u) - b - (a - b) = 0 := by rw [h]; abel
      simpa using this
    have := congrArg norm this
    rw [norm_smul, hu] at this
    simp at this
    exact hτ this
  have h2 := congrArg (fun p => ⟪p, vv u⟫) h
  simp only [inner_sub_left, inner_add_left, inner_smul_left, inner_u_vv hu] at h2
  simp at h2
  have : (1 - ρ) * (⟪a, vv u⟫ - ⟪b, vv u⟫) = 0 := by linarith
  rcases mul_eq_zero.mp this with h3 | h3
  · exact absurd (by linarith) hρ
  · linarith

theorem inner_seg {a b : Plane} (w : Plane) (hab : ⟪a, w⟫ = ⟪b, w⟫) {z : Plane} (hz : z ∈ segment ℝ a b) : ⟪z, w⟫ = ⟪a, w⟫ := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  rw [inner_add_left, inner_smul_left, inner_smul_left, ← hab]
  simp
  linear_combination ⟪a, w⟫ * hst

section
variable {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m : ℕ}

theorem zP_fpt (V u : Plane) (ℓ γ : ℝ) (j : ℕ) : zP V u ℓ γ j = fpt V u (j * ℓ * Real.cos γ) (j * ℓ * Real.sin γ) := rfl

theorem zP_mem_side (H : RedOK B y t m) {j : ℕ} (hj : j ≤ m) :
    zP (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ j ∈ segment ℝ (B.P.v 0) (B.P.v 1) := by
  set d : Plane := ((‖eB B‖ / m) * Real.cos γ) • uB B γ + ((‖eB B‖ / m) * Real.sin γ) • vv (uB B γ) with hd
  have h1 := zP_line (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ j
  have h2 := zP_line (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ m
  rw [zP_m H] at h2
  rw [h1]
  have hm : (0 : ℝ) ≤ 0 := le_rfl
  have := line_mem (B.P.v 0) d (r := 0) (s := (j : ℝ)) (t := (m : ℝ)) (Or.inl ⟨Nat.cast_nonneg j, by exact_mod_cast hj⟩)
  rw [zero_smul, add_zero, ← h2] at this
  exact this

theorem Tin_near (H : RedOK B y t m) {j : ℕ} {z : Plane} (hj : j < m) (hz : z ∈ Tin H j) :
    ∃ p ∈ segment ℝ (B.P.v 0) (B.P.v 1), dist z p ≤ 6 * ell B m := by
  refine ⟨zP (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ j, zP_mem_side H hj.le, ?_⟩
  obtain ⟨ha, hb, hc, hd⟩ := (Tin_iff H j z).mp hz
  have hu := uB_norm B
  have hℓ : 0 < ell B m := ell_pos H
  have hs := Real.sin_pos_of_pos_of_lt_pi H.std.1 (gamma_lt_pi H)
  have hs1 : Real.sin γ ≤ 1 := Real.sin_le_one γ
  have hc1 : |Real.cos γ| ≤ 1 := Real.abs_cos_le_one γ
  have hzp : z - zP (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ j =
      (fx (B.P.v 0) (uB B γ) z - j * ell B m * Real.cos γ) • uB B γ +
        (fy (B.P.v 0) (uB B γ) z - j * (ell B m * Real.sin γ)) • vv (uB B γ) := by
    conv_lhs => rw [← fpt_fco hu (B.P.v 0) z]
    unfold fpt zP ell
    module
  have hsq := tin_arith (ell B m) (Real.sin γ) (Real.cos γ) (fx (B.P.v 0) (uB B γ) z) (fy (B.P.v 0) (uB B γ) z) j hℓ hs hs1 hc1
    ha hb (by unfold bq at hc; exact hc) hd
  rw [dist_eq_norm, hzp]
  have hn := norm_comb hu (fx (B.P.v 0) (uB B γ) z - j * ell B m * Real.cos γ) (fy (B.P.v 0) (uB B γ) z - j * (ell B m * Real.sin γ))
  have h0 := norm_nonneg ((fx (B.P.v 0) (uB B γ) z - j * ell B m * Real.cos γ) • uB B γ +
      (fy (B.P.v 0) (uB B γ) z - j * (ell B m * Real.sin γ)) • vv (uB B γ))
  by_contra hlt
  push Not at hlt
  nlinarith

end

end Erdos634.Draft.Wk51
