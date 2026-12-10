import Erdos634.Draft.Wk36B

/-!
# Wk36V1: the edge vectors of an equiangular `M`-gon with arbitrary sides (DCG 48 (2012), Theorem 2.1 (v) existence, step (a))

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.  This file is only the FIRST step of
(v): the printed statement (v) is NOT proved (named blockers in `internal working notes`, section on (v)).
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, Theorem 2.1 (v) and its existence proof, pp. 334-336); the algebra generalises `Wk35.edge_rot`
and `Wk35.reg_struct` from equal sides to arbitrary sides (`rot_step_gen`).

`edge_rot_gen`: if all angles of `P : ConvPoly M` are equal, `s_j E_{j+1} = s_{j+1} Rot(2π/M) E_j` for the edge vectors `E_j = v_{j+1} - v_j`.
`edge_closed_form`: there is a unit vector `u` with `E_j = s_j Rot(j · 2π/M) u` for every `j : Fin M`.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.LaczFormal.Thm21 Erdos634.Laczkovich9z3 Erdos634.Draft.Wk35

namespace Erdos634.Draft.Wk36

section poly
variable {M : ℕ} [NeZero M]

theorem edge_rot_gen (P : ConvPoly M) (ha : ∀ i, P.angle i = P.angle 0) (j : Fin M) :
    P.side j * E0 P (j + 1) = P.side (j + 1) * (Real.cos (dd M) * E0 P j - Real.sin (dd M) * E1 P j) ∧
    P.side j * E1 P (j + 1) = P.side (j + 1) * (Real.sin (dd M) * E0 P j + Real.cos (dd M) * E1 P j) := by
  have hM := P.three_le
  have hA := Erdos634.Laczkovich9z4.angle_const P (P.angle 0) ha
  have hcastM : (((M - 2 : ℕ) : ℝ)) = (M : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hAeq : P.angle (j + 1) = Real.pi - dd M := by
    rw [ha, hA, hcastM]; unfold dd; field_simp
  have hcc := cos_corner P j
  rw [hAeq, Real.cos_pi_sub] at hcc
  have hsq0 := side_sq P j
  have hsq1 := side_sq P (j + 1)
  have hpa := side_pos P j
  have hpb := side_pos P (j + 1)
  have hcr := cross_pos P j
  obtain ⟨hcs, hsin⟩ := dd_cos_sin hM
  exact rot_step_gen hpa hpb hcs hsin hsq0.symm hsq1.symm (by nlinarith [hcc]) hcr

/-- **Closed form of the edges of an equiangular polygon**: `E_j = s_j Rot(j d) u`, `d = 2π/M`, `|u| = 1`. -/
theorem edge_closed_form (P : ConvPoly M) (ha : ∀ i, P.angle i = P.angle 0) :
    ∃ u0 u1 : ℝ, u0 ^ 2 + u1 ^ 2 = 1 ∧ ∀ j : Fin M,
      E0 P j = P.side j * (Real.cos (j.val * dd M) * u0 - Real.sin (j.val * dd M) * u1) ∧
      E1 P j = P.side j * (Real.sin (j.val * dd M) * u0 + Real.cos (j.val * dd M) * u1) := by
  have hM := P.three_le
  obtain ⟨hcs, hsin⟩ := dd_cos_sin hM
  have p0 := side_pos P 0
  have hsq0 := side_sq P 0
  refine ⟨E0 P 0 / P.side 0, E1 P 0 / P.side 0, ?_, ?_⟩
  · have : (E0 P 0 / P.side 0) ^ 2 + (E1 P 0 / P.side 0) ^ 2 = (E0 P 0 ^ 2 + E1 P 0 ^ 2) / P.side 0 ^ 2 := by ring
    rw [this, ← hsq0]; exact div_self (pow_ne_zero 2 p0.ne')
  · refine fin_ind hM _ ?_ ?_
    · simp only [Fin.val_zero, Nat.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero, zero_add]
      constructor <;> field_simp
    · intro j hj
      obtain ⟨r0, r1⟩ := edge_rot_gen P ha j
      obtain ⟨cj, sj⟩ := cs_succ hM j
      have pj := side_pos P j
      have pj1 := side_pos P (j + 1)
      have ea : Real.cos (((j.val : ℝ) + 1) * dd M) = Real.cos (j.val * dd M) * Real.cos (dd M) - Real.sin (j.val * dd M) * Real.sin (dd M) := by
        rw [add_mul, one_mul, Real.cos_add]
      have eb : Real.sin (((j.val : ℝ) + 1) * dd M) = Real.sin (j.val * dd M) * Real.cos (dd M) + Real.cos (j.val * dd M) * Real.sin (dd M) := by
        rw [add_mul, one_mul, Real.sin_add]
      rw [cj, sj, ea, eb]
      rw [hj.1, hj.2] at r0 r1
      constructor
      · apply mul_left_cancel₀ pj.ne'
        rw [r0]; ring
      · apply mul_left_cancel₀ pj.ne'
        rw [r1]; ring

end poly

end Erdos634.Draft.Wk36

#print axioms Erdos634.Draft.Wk36.edge_rot_gen
#print axioms Erdos634.Draft.Wk36.edge_closed_form
