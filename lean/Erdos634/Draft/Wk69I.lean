import Mathlib
import Erdos634.Draft.Wk69F
import Erdos634.Draft.LaczFormalThm21Def

/-!
# Wk69I: a rational triangle with prescribed angles from commensurable sines (item 15c, atom R11a)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 333-334: "sin alpha, sin beta, sin gamma are pairwise commensurable", the rational triangle of the existence discussion; law of sines).

`exists_RTri_angles`: for `alpha, beta, gamma > 0` with `alpha + beta + gamma = pi` and `sin alpha`, `sin beta` commensurable with `sin gamma` there is a rational triangle `R` (sides `a, b, c` rational) with
`vang R.Delta 0 = alpha`, `vang R.Delta 1 = gamma`, `vang R.Delta 2 = beta`.  Sides: `(a, b, c) = (sin alpha / sin gamma, 1, sin beta / sin gamma)` (rational by commensurability).
Key identity (`sin_law_cos`): `sin^2 y + sin^2 z - sin^2 x = 2 sin y sin z cos x` for `x + y + z = pi`.
-/

namespace Erdos634.Draft.Wk69

open Erdos634.Geometry Erdos634.LaczL22 Erdos634.LaczL35 Erdos634.Draft.LaczFormal.Thm21

theorem sin_law_cos (x y z : ℝ) (h : x + y + z = Real.pi) :
    Real.sin y ^ 2 + Real.sin z ^ 2 - Real.sin x ^ 2 = 2 * Real.sin y * Real.sin z * Real.cos x := by
  have hx : x = Real.pi - (y + z) := by linarith
  rw [hx, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_add, Real.cos_add]
  nlinarith [Real.sin_sq_add_cos_sq y, Real.sin_sq_add_cos_sq z]

theorem sin_tri_ineq (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h : x + y + z = Real.pi) :
    Real.sin x < Real.sin y + Real.sin z := by
  have hx' : x = Real.pi - (y + z) := by linarith
  have sy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy (by linarith)
  have sz : 0 < Real.sin z := Real.sin_pos_of_pos_of_lt_pi hz (by linarith)
  have cz : Real.cos z < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith : z ≤ Real.pi) hz
    simpa using this
  rw [hx', Real.sin_pi_sub, Real.sin_add]
  nlinarith [Real.cos_le_one y, mul_pos sy (sub_pos.mpr cz), mul_nonneg sz.le (sub_nonneg.mpr (Real.cos_le_one y))]

theorem exists_RTri_angles {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hs : α + β + γ = Real.pi)
    (h1 : Comm (Real.sin α) (Real.sin γ)) (h2 : Comm (Real.sin β) (Real.sin γ)) :
    ∃ R : RTri, vang R.Δ 0 = α ∧ vang R.Δ 1 = γ ∧ vang R.Δ 2 = β := by
  have sα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (by linarith)
  have sβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith)
  have sγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ (by linarith)
  obtain ⟨p1, q1, hp1, hq1, e1⟩ := h1
  obtain ⟨p2, q2, hp2, hq2, e2⟩ := h2
  have hp1R : (0 : ℝ) < p1 := by exact_mod_cast hp1
  have hp2R : (0 : ℝ) < p2 := by exact_mod_cast hp2
  have hq1R : (0 : ℝ) < q1 := by exact_mod_cast hq1
  have hq2R : (0 : ℝ) < q2 := by exact_mod_cast hq2
  set A : ℚ := (q1 : ℚ) / p1 with hA
  set B : ℚ := (q2 : ℚ) / p2 with hB
  have hAR : (A : ℝ) = (q1 : ℝ) / p1 := by rw [hA]; push_cast; ring
  have hBR : (B : ℝ) = (q2 : ℝ) / p2 := by rw [hB]; push_cast; ring
  have eα : Real.sin α = (A : ℝ) * Real.sin γ := by rw [hAR]; field_simp; linarith
  have eβ : Real.sin β = (B : ℝ) * Real.sin γ := by rw [hBR]; field_simp; linarith
  have hApos : (0 : ℝ) < A := by rw [hAR]; positivity
  have hBpos : (0 : ℝ) < B := by rw [hBR]; positivity
  have hAq : 0 < A := by exact_mod_cast hApos
  have hBq : 0 < B := by exact_mod_cast hBpos
  -- triangle inequalities from the sines
  have t1 := sin_tri_ineq α β γ hα hβ hγ hs
  have t2 := sin_tri_ineq γ α β hγ hα hβ (by linarith)
  have t3 := sin_tri_ineq β α γ hβ hα hγ (by linarith)
  rw [eα, eβ] at t1 t3
  rw [eα, eβ] at t2
  have i1 : (A : ℝ) < 1 + B := by nlinarith
  have i2 : (1 : ℝ) < A + B := by nlinarith
  have i3 : (B : ℝ) < A + 1 := by nlinarith
  obtain ⟨R, ra, rb, rc⟩ := exists_RTri_rat A 1 B hAq one_pos hBq (by exact_mod_cast i1) (by exact_mod_cast i2) (by exact_mod_cast i3)
  have raR : (R.a : ℝ) = A := by rw [ra]
  have rbR : (R.b : ℝ) = 1 := by rw [rb]; simp
  have rcR : (R.c : ℝ) = B := by rw [rc]
  have k0 := sin_law_cos α β γ hs
  have k1 := sin_law_cos γ α β (by linarith)
  have k2 := sin_law_cos β α γ (by linarith)
  have hsγ2 : Real.sin γ ^ 2 ≠ 0 := (pow_pos sγ 2).ne'
  refine ⟨R, ?_, ?_, ?_⟩
  · apply Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩ ⟨hα.le, by linarith⟩
    show Real.cos (vang R.Δ 0) = Real.cos α
    rw [Erdos634.Draft.Wk22EquiInf.cos_vang0, raR, rbR, rcR, div_eq_iff (by positivity)]
    rw [eα, eβ] at k0
    have : Real.sin γ ^ 2 * ((1 ^ 2 + (B : ℝ) ^ 2 - (A : ℝ) ^ 2)) = Real.sin γ ^ 2 * (Real.cos α * (2 * 1 * B)) := by
      linear_combination k0
    exact (mul_left_cancel₀ hsγ2 this)
  · apply Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩ ⟨hγ.le, by linarith⟩
    show Real.cos (vang R.Δ 1) = Real.cos γ
    rw [Erdos634.Draft.Wk22EquiInf.cos_vang1, raR, rbR, rcR, div_eq_iff (by positivity)]
    rw [eα, eβ] at k1
    have : Real.sin γ ^ 2 * (((A : ℝ) ^ 2 + (B : ℝ) ^ 2 - 1 ^ 2)) = Real.sin γ ^ 2 * (Real.cos γ * (2 * A * B)) := by
      linear_combination k1
    exact (mul_left_cancel₀ hsγ2 this)
  · apply Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩ ⟨hβ.le, by linarith⟩
    show Real.cos (vang R.Δ 2) = Real.cos β
    rw [Erdos634.LaczThm33If.cos_vang2, raR, rbR, rcR, div_eq_iff (by positivity)]
    rw [eα, eβ] at k2
    have : Real.sin γ ^ 2 * (((A : ℝ) ^ 2 + 1 ^ 2 - (B : ℝ) ^ 2)) = Real.sin γ ^ 2 * (Real.cos β * (2 * A * 1)) := by
      linear_combination k2
    exact (mul_left_cancel₀ hsγ2 this)

/-- witness (every hypothesis holds): `gamma = pi/2`, `alpha = arcsin (3/5)`, `beta = pi/2 - alpha` (the 3-4-5 angles: `sin alpha = 3/5`, `sin beta = 4/5`, `sin gamma = 1`, commensurable);
the conclusion gives a rational triangle with exactly these angles -/
theorem exists_RTri_angles_witness : ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = Real.pi ∧
    Comm (Real.sin α) (Real.sin γ) ∧ Comm (Real.sin β) (Real.sin γ) ∧
    ∃ R : RTri, vang R.Δ 0 = α ∧ vang R.Δ 1 = γ ∧ vang R.Δ 2 = β := by
  have h35 : Real.sin (Real.arcsin (3 / 5)) = 3 / 5 := Real.sin_arcsin (by norm_num) (by norm_num)
  have hα0 : 0 < Real.arcsin (3 / 5) := Real.arcsin_pos.mpr (by norm_num)
  have hα1 : Real.arcsin (3 / 5) < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr (by norm_num)
  have hβs : Real.sin (Real.pi / 2 - Real.arcsin (3 / 5)) = 4 / 5 := by
    rw [Real.sin_pi_div_two_sub, Real.cos_arcsin]
    have : (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hs : Real.arcsin (3 / 5) + (Real.pi / 2 - Real.arcsin (3 / 5)) + Real.pi / 2 = Real.pi := by ring
  have c1 : Comm (Real.sin (Real.arcsin (3 / 5))) (Real.sin (Real.pi / 2)) := ⟨5, 3, by norm_num, by norm_num, by rw [h35, Real.sin_pi_div_two]; norm_num⟩
  have c2 : Comm (Real.sin (Real.pi / 2 - Real.arcsin (3 / 5))) (Real.sin (Real.pi / 2)) :=
    ⟨5, 4, by norm_num, by norm_num, by rw [hβs, Real.sin_pi_div_two]; norm_num⟩
  exact ⟨Real.arcsin (3 / 5), Real.pi / 2 - Real.arcsin (3 / 5), Real.pi / 2, hα0, by linarith, by positivity, hs, c1, c2,
    exists_RTri_angles hα0 (by linarith) (by positivity) hs c1 c2⟩

/-- negative control: the hypothesis `Comm` fails for `sin (pi/6) = 1/2` against `sin (pi/3) = sqrt 3/2` is a statement about irrationality of `sqrt 3`, not proved here;
what IS checked: `Comm 1 2` holds and `Comm` of a number with `0` fails (`p * x = q * 0` forces `x = 0`) -/
theorem comm_zero_fails (x : ℝ) (hx : x ≠ 0) : ¬ Comm x 0 := by
  rintro ⟨p, q, hp, hq, h⟩
  have : (p : ℝ) * x = 0 := by simpa using h
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd (by exact_mod_cast h0 : p = 0) hp.ne'
  · exact hx h0

#print axioms Erdos634.Draft.Wk69.exists_RTri_angles_witness
#print axioms Erdos634.Draft.Wk69.exists_RTri_angles
#print axioms Erdos634.Draft.Wk69.sin_law_cos

end Erdos634.Draft.Wk69
