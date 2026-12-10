import Erdos634.Draft.Wk35RegStruct

/-!
# Wk36B: the edge vectors of a hexagon with all angles `2π/3` and `side i = side (i+3)` (DCG 48 (2012), Theorem 2.1 (vi) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, Theorem 2.1 (vi) and its existence proof, pp. 335-336: "it is easy to see that `A`
can be decomposed into three parallelograms of sides `a_1, a_2`; `a_3, a_1`; and `a_2, a_3`"); the edge-step algebra follows `Wk35.rot_step`.

* `rot_step_gen`: unequal-length version of `Wk35.rot_step` (`f = (|f|/|e|) Rot(d) e`).
* `hex_step`: every edge of a hexagon with all angles `2π/3` is the previous one rotated by `π/3` and scaled by the ratio of the sides.
* `hex_edges`: with sides `s_0, s_1, s_2, s_0, s_1, s_2` there are `u, w : Plane` with `cross2 u w > 0` and
  `e_0 = s_0 u, e_1 = s_1 w, e_2 = s_2 (w - u), e_3 = -s_0 u, e_4 = -s_1 w, e_5 = s_2 (u - w)`, `e_j = v_{j+1} - v_j`.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.LaczFormal.Thm21 Erdos634.Laczkovich9z3

namespace Erdos634.Draft.Wk36

theorem rot_step_gen {e0 e1 f0 f1 a b c s : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : c ^ 2 + s ^ 2 = 1) (hs : 0 < s)
    (hn : e0 ^ 2 + e1 ^ 2 = a ^ 2) (hn' : f0 ^ 2 + f1 ^ 2 = b ^ 2) (hdot : e0 * f0 + e1 * f1 = a * b * c)
    (hcr : 0 < e0 * f1 - e1 * f0) :
    a * f0 = b * (c * e0 - s * e1) ∧ a * f1 = b * (s * e0 + c * e1) := by
  have hab : 0 < a / b := div_pos ha hb
  have h := Erdos634.Draft.Wk35.rot_step (e0 := e0) (e1 := e1) (f0 := a / b * f0) (f1 := a / b * f1) (s2 := a ^ 2) (c := c) (s := s)
    (by positivity) hc hs hn
    (by
      have : (a / b * f0) ^ 2 + (a / b * f1) ^ 2 = (a / b) ^ 2 * (f0 ^ 2 + f1 ^ 2) := by ring
      rw [this, hn']; field_simp)
    (by
      have : e0 * (a / b * f0) + e1 * (a / b * f1) = a / b * (e0 * f0 + e1 * f1) := by ring
      rw [this, hdot]; field_simp)
    (by
      have : e0 * (a / b * f1) - e1 * (a / b * f0) = a / b * (e0 * f1 - e1 * f0) := by ring
      rw [this]; exact mul_pos hab hcr)
  constructor
  · have e : a * f0 = b * (a / b * f0) := by field_simp
    rw [e, h.1]
  · have e : a * f1 = b * (a / b * f1) := by field_simp
    rw [e, h.2]

theorem cos_two_thirds : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]

theorem sin_third_pos : 0 < Real.sin (Real.pi / 3) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

theorem sin_third_sq : Real.sin (Real.pi / 3) ^ 2 = 3 / 4 := by
  have := Real.sin_sq_add_cos_sq (Real.pi / 3)
  rw [Real.cos_pi_div_three] at this
  linarith

theorem hex_step (P : ConvPoly 6) (hang : ∀ i, P.angle i = 2 * Real.pi / 3) (j : Fin 6) :
    P.side j * E0 P (j + 1) = P.side (j + 1) * (1 / 2 * E0 P j - Real.sin (Real.pi / 3) * E1 P j) ∧
    P.side j * E1 P (j + 1) = P.side (j + 1) * (Real.sin (Real.pi / 3) * E0 P j + 1 / 2 * E1 P j) := by
  have hcc := cos_corner P j
  rw [hang (j + 1), cos_two_thirds] at hcc
  have hs := side_sq P j
  have hs' := side_sq P (j + 1)
  have hpa := side_pos P j
  have hpb := side_pos P (j + 1)
  have hcr := cross_pos P j
  have hc : (1 / 2 : ℝ) ^ 2 + Real.sin (Real.pi / 3) ^ 2 = 1 := by rw [sin_third_sq]; norm_num
  exact rot_step_gen hpa hpb hc sin_third_pos hs.symm hs'.symm (by linarith [hcc]) hcr

theorem norm_step {s s' a b a' b' x0 x1 κ : ℝ} (hs : 0 < s) (ha : a = s * x0) (hb : b = s * x1)
    (h1 : s * a' = s' * (1 / 2 * a - κ * b)) (h2 : s * b' = s' * (κ * a + 1 / 2 * b)) :
    a' = s' * (x0 / 2 - κ * x1) ∧ b' = s' * (κ * x0 + x1 / 2) := by
  constructor
  · apply mul_left_cancel₀ hs.ne'
    linear_combination h1 + (s' / 2) * ha - (s' * κ) * hb
  · apply mul_left_cancel₀ hs.ne'
    linear_combination h2 + (s' * κ) * ha + (s' / 2) * hb

theorem E0_eq {M : ℕ} [NeZero M] (P : ConvPoly M) (j j' : Fin M) (h : j + 1 = j') : E0 P j = P.v j' 0 - P.v j 0 := by
  subst h; rfl

theorem E1_eq {M : ℕ} [NeZero M] (P : ConvPoly M) (j j' : Fin M) (h : j + 1 = j') : E1 P j = P.v j' 1 - P.v j 1 := by
  subst h; rfl

theorem vec_eq {x y : Plane} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1

set_option maxHeartbeats 1600000 in
/-- **The edge vectors of a hexagon with all angles `2π/3` and opposite sides equal.** -/
theorem hex_edges (P : ConvPoly 6) (hang : ∀ i, P.angle i = 2 * Real.pi / 3) (hsym : ∀ i, P.side i = P.side (i + 3)) :
    ∃ u w : Plane, 0 < cross2 u w ∧ P.v 1 - P.v 0 = P.side 0 • u ∧ P.v 2 - P.v 1 = P.side 1 • w ∧
      P.v 3 - P.v 2 = P.side 2 • (w - u) ∧ P.v 4 - P.v 3 = (-P.side 0) • u ∧ P.v 5 - P.v 4 = (-P.side 1) • w ∧
      P.v 0 - P.v 5 = P.side 2 • (u - w) := by
  have e1 : (0 : Fin 6) + 1 = 1 := by decide
  have e2 : (1 : Fin 6) + 1 = 2 := by decide
  have e3 : (2 : Fin 6) + 1 = 3 := by decide
  have e4 : (3 : Fin 6) + 1 = 4 := by decide
  have e5 : (4 : Fin 6) + 1 = 5 := by decide
  have e6 : (5 : Fin 6) + 1 = 0 := by decide
  have s3 : P.side 3 = P.side 0 := (hsym 0).symm
  have s4 : P.side 4 = P.side 1 := (hsym 1).symm
  have s5 : P.side 5 = P.side 2 := (hsym 2).symm
  have h0 := hex_step P hang 0
  have h1 := hex_step P hang 1
  have h2 := hex_step P hang 2
  have h3 := hex_step P hang 3
  have h4 := hex_step P hang 4
  rw [e1] at h0
  rw [e2] at h1
  rw [e3] at h2
  rw [e4] at h3
  rw [e5] at h4
  have p0 := side_pos P 0
  have p1 := side_pos P 1
  have p2 := side_pos P 2
  have p3 := side_pos P 3
  have p4 := side_pos P 4
  have hsq0 := side_sq P 0
  have hκp : 0 < Real.sin (Real.pi / 3) := sin_third_pos
  have hκ2 : Real.sin (Real.pi / 3) ^ 2 = 3 / 4 := sin_third_sq
  generalize Real.sin (Real.pi / 3) = κ at h0 h1 h2 h3 h4 hκp hκ2
  have hu : (E0 P 0 / P.side 0) ^ 2 + (E1 P 0 / P.side 0) ^ 2 = 1 := by
    have : (E0 P 0 / P.side 0) ^ 2 + (E1 P 0 / P.side 0) ^ 2 = (E0 P 0 ^ 2 + E1 P 0 ^ 2) / P.side 0 ^ 2 := by ring
    rw [this, ← hsq0]; exact div_self (pow_ne_zero 2 p0.ne')
  obtain ⟨u0, hu0⟩ : ∃ u0, u0 = E0 P 0 / P.side 0 := ⟨_, rfl⟩
  obtain ⟨u1, hu1⟩ : ∃ u1, u1 = E1 P 0 / P.side 0 := ⟨_, rfl⟩
  rw [← hu0, ← hu1] at hu
  have A0 : E0 P 0 = P.side 0 * u0 := by rw [hu0]; field_simp
  have B0 : E1 P 0 = P.side 0 * u1 := by rw [hu1]; field_simp
  obtain ⟨A1, B1⟩ := norm_step p0 A0 B0 h0.1 h0.2
  obtain ⟨A2, B2⟩ := norm_step p1 A1 B1 h1.1 h1.2
  have R0 : (u0 / 2 - κ * u1) / 2 - κ * (κ * u0 + u1 / 2) = (u0 / 2 - κ * u1) - u0 := by
    linear_combination (-u0) * hκ2
  have R1 : κ * (u0 / 2 - κ * u1) + (κ * u0 + u1 / 2) / 2 = (κ * u0 + u1 / 2) - u1 := by
    linear_combination (-u1) * hκ2
  rw [R0] at A2
  rw [R1] at B2
  obtain ⟨A3, B3⟩ := norm_step p2 A2 B2 h2.1 h2.2
  have R2 : ((u0 / 2 - κ * u1) - u0) / 2 - κ * ((κ * u0 + u1 / 2) - u1) = -u0 := by
    linear_combination (-u0) * hκ2
  have R3 : κ * ((u0 / 2 - κ * u1) - u0) + ((κ * u0 + u1 / 2) - u1) / 2 = -u1 := by
    linear_combination (-u1) * hκ2
  rw [R2] at A3
  rw [R3] at B3
  obtain ⟨A4, B4⟩ := norm_step p3 A3 B3 h3.1 h3.2
  obtain ⟨A5, B5⟩ := norm_step p4 A4 B4 h4.1 h4.2
  have R4 : ((-u0) / 2 - κ * (-u1)) / 2 - κ * (κ * (-u0) + (-u1) / 2) = u0 - (u0 / 2 - κ * u1) := by
    linear_combination u0 * hκ2
  have R5 : κ * ((-u0) / 2 - κ * (-u1)) + (κ * (-u0) + (-u1) / 2) / 2 = u1 - (κ * u0 + u1 / 2) := by
    linear_combination u1 * hκ2
  rw [R4] at A5
  rw [R5] at B5
  rw [E0_eq P 0 1 e1] at A0
  rw [E1_eq P 0 1 e1] at B0
  rw [E0_eq P 1 2 e2] at A1
  rw [E1_eq P 1 2 e2] at B1
  rw [E0_eq P 2 3 e3] at A2
  rw [E1_eq P 2 3 e3] at B2
  rw [E0_eq P 3 4 e4, s3] at A3
  rw [E1_eq P 3 4 e4, s3] at B3
  rw [E0_eq P 4 5 e5, s4] at A4
  rw [E1_eq P 4 5 e5, s4] at B4
  rw [E0_eq P 5 0 e6, s5] at A5
  rw [E1_eq P 5 0 e6, s5] at B5
  refine ⟨mkPt u0 u1, mkPt (u0 / 2 - κ * u1) (κ * u0 + u1 / 2), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [cross2, mkPt_zero, mkPt_one]
    have : u0 * (κ * u0 + u1 / 2) - u1 * (u0 / 2 - κ * u1) = κ := by linear_combination κ * hu
    rw [this]; exact hκp
  · exact vec_eq (by simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]; linarith [A0])
      (by simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one]; linarith [B0])
  · exact vec_eq (by simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]; linarith [A1])
      (by simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one]; linarith [B1])
  · exact vec_eq (by simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]; linarith [A2])
      (by simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one]; linarith [B2])
  · exact vec_eq (by simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]; linarith [A3])
      (by simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one]; linarith [B3])
  · exact vec_eq (by simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]; linarith [A4])
      (by simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one]; linarith [B4])
  · exact vec_eq (by simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]; linarith [A5])
      (by simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one]; linarith [B5])

end Erdos634.Draft.Wk36

#print axioms Erdos634.Draft.Wk36.hex_edges
