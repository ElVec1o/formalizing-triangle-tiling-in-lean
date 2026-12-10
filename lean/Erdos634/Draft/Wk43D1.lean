import Erdos634.Draft.Wk36D
import Erdos634.Draft.Wk36B

/-!
# Wk43D1: arithmetic of the edge steps of a polygon with angles `pi/3`, `2 pi/3` (DCG 48 (2012), Theorem 2.1 (viii) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 336: "Since A is rational and each angle of A equals pi/3 or 2pi/3, it follows that A
can be decomposed into congruent regular triangles"); edge-step algebra after `Wk36B.hex_step`, `Wk35.rot_step`.

* `common_unit_all`: the sides of a rational polygon are positive integer multiples of one unit `eps` (all `M` sides; `Wk36D.common_unit` is for three).
* `edge_step`: at an angle `pi/3` or `2 pi/3` the next edge is the previous one rotated by `pi/3` (resp. `2pi/3`) and rescaled.
* `D6`, `D6_rot60`, `D6_rot120`: the six unit lattice directions in the basis `(u, w)`, `Rot60 (a,b) = (-b, a+b)`, `Rot120 (a,b) = (-(a+b), a)`.
* `rot_dir_60`, `rot_dir_120`: the coordinate identities (they use `sin(pi/3)^2 = 3/4`).
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.Wk36 Erdos634.Laczkovich9z3

namespace Erdos634.Draft.Wk43

theorem common_unit_all {M : ℕ} [NeZero M] (P : ConvPoly M) (hr : RationalPoly P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, ∃ n : ℕ, 0 < n ∧ P.side i = n * ε := by
  have hs0 : 0 < P.side 0 := side_pos P 0
  have hc : ∀ i : Fin M, ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ (p : ℝ) * P.side 0 = q * P.side i := fun i => hr 0 i
  choose p q hp hq hpq using hc
  set Q : ℕ := ∏ i, q i with hQ
  have hQpos : 0 < Q := Finset.prod_pos (fun i _ => hq i)
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQpos
  refine ⟨P.side 0 / Q, by positivity, fun i => ?_⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ∏ j ∈ Finset.univ.erase i, q j := ⟨_, rfl⟩
  have hRpos : 0 < R := by rw [hR]; exact Finset.prod_pos (fun j _ => hq j)
  refine ⟨p i * R, Nat.mul_pos (hp i) hRpos, ?_⟩
  have hmul : (q i : ℝ) * (R : ℝ) = Q := by
    have := Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)
    rw [hQ, hR]; exact_mod_cast this
  have e := hpq i
  have key : P.side i * Q = ((p i : ℝ) * R) * P.side 0 := by
    rw [← hmul]; linear_combination (-(R : ℝ)) * e
  rw [Nat.cast_mul, mul_div_assoc', eq_div_iff hQR.ne']
  linarith [key]

theorem edge_step {M : ℕ} [NeZero M] (P : ConvPoly M) (j : Fin M)
    (hA : P.angle (j + 1) = Real.pi / 3 ∨ P.angle (j + 1) = 2 * Real.pi / 3) :
    ∃ c : ℝ, (c = 1 / 2 ∨ c = -(1 / 2)) ∧
      P.side j * E0 P (j + 1) = P.side (j + 1) * (c * E0 P j - Real.sin (Real.pi / 3) * E1 P j) ∧
      P.side j * E1 P (j + 1) = P.side (j + 1) * (Real.sin (Real.pi / 3) * E0 P j + c * E1 P j) := by
  have hcc := cos_corner P j
  have hs := side_sq P j
  have hs' := side_sq P (j + 1)
  have hpa := side_pos P j
  have hpb := side_pos P (j + 1)
  have hcr := cross_pos P j
  have hκ := sin_third_sq
  rcases hA with h | h
  · rw [h, Real.cos_pi_div_three] at hcc
    have hc : (-(1 / 2) : ℝ) ^ 2 + Real.sin (Real.pi / 3) ^ 2 = 1 := by rw [sin_third_sq]; norm_num
    refine ⟨-(1 / 2), Or.inr rfl, ?_⟩
    exact rot_step_gen hpa hpb hc sin_third_pos hs.symm hs'.symm (by linarith [hcc]) hcr
  · rw [h, cos_two_thirds] at hcc
    have hc : (1 / 2 : ℝ) ^ 2 + Real.sin (Real.pi / 3) ^ 2 = 1 := by rw [sin_third_sq]; norm_num
    refine ⟨1 / 2, Or.inl rfl, ?_⟩
    exact rot_step_gen hpa hpb hc sin_third_pos hs.symm hs'.symm (by linarith [hcc]) hcr

/-- the six unit lattice directions (coordinates in the basis `u, w` with `w = Rot60 u`). -/
def D6 : Finset (ℤ × ℤ) := {(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)}

theorem D6_rot60 : ∀ x ∈ D6, (-x.2, x.1 + x.2) ∈ D6 := by decide
theorem D6_rot120 : ∀ x ∈ D6, (-(x.1 + x.2), x.1) ∈ D6 := by decide

theorem rot_dir_60 {κ u0 u1 a b n n' ε f0 f1 : ℝ} (hκ : κ ^ 2 = 3 / 4) (hε : 0 < ε) (hn : 0 < n)
    (e0 : (n * ε) * f0 = (n' * ε) * ((1 / 2) * (n * (a * u0 + b * (u0 / 2 - κ * u1))) - κ * (n * (a * u1 + b * (κ * u0 + u1 / 2)))))
    (e1 : (n * ε) * f1 = (n' * ε) * (κ * (n * (a * u0 + b * (u0 / 2 - κ * u1))) + (1 / 2) * (n * (a * u1 + b * (κ * u0 + u1 / 2))))) :
    f0 = n' * ((-b) * u0 + (a + b) * (u0 / 2 - κ * u1)) ∧ f1 = n' * ((-b) * u1 + (a + b) * (κ * u0 + u1 / 2)) := by
  have hne : n * ε ≠ 0 := (mul_pos hn hε).ne'
  constructor
  · apply mul_left_cancel₀ hne
    linear_combination e0 + (n' * ε * n * (-b * u0)) * hκ
  · apply mul_left_cancel₀ hne
    linear_combination e1 + (n' * ε * n * (-b * u1)) * hκ

theorem rot_dir_120 {κ u0 u1 a b n n' ε f0 f1 : ℝ} (hκ : κ ^ 2 = 3 / 4) (hε : 0 < ε) (hn : 0 < n)
    (e0 : (n * ε) * f0 = (n' * ε) * ((-(1 / 2)) * (n * (a * u0 + b * (u0 / 2 - κ * u1))) - κ * (n * (a * u1 + b * (κ * u0 + u1 / 2)))))
    (e1 : (n * ε) * f1 = (n' * ε) * (κ * (n * (a * u0 + b * (u0 / 2 - κ * u1))) + (-(1 / 2)) * (n * (a * u1 + b * (κ * u0 + u1 / 2))))) :
    f0 = n' * ((-(a + b)) * u0 + a * (u0 / 2 - κ * u1)) ∧ f1 = n' * ((-(a + b)) * u1 + a * (κ * u0 + u1 / 2)) := by
  have hne : n * ε ≠ 0 := (mul_pos hn hε).ne'
  constructor
  · apply mul_left_cancel₀ hne
    linear_combination e0 + (n' * ε * n * (-b * u0)) * hκ
  · apply mul_left_cancel₀ hne
    linear_combination e1 + (n' * ε * n * (-b * u1)) * hκ

end Erdos634.Draft.Wk43

#print axioms Erdos634.Draft.Wk43.common_unit_all
#print axioms Erdos634.Draft.Wk43.edge_step
#print axioms Erdos634.Draft.Wk43.rot_dir_60
#print axioms Erdos634.Draft.Wk43.rot_dir_120
