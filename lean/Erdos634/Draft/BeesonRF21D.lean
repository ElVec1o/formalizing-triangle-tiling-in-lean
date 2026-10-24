import Mathlib
import Erdos634.Draft.BeesonRF21C
import Erdos634.Draft.BeesonZ61W

/-!
# Witness for BeesonRF21C on the kernel-checked 143-tiling of `(39,49,55)` by `(3,5,7)`

NOTE, UNAUDITED.  Credit: Beeson-Zhang (arXiv 2604.01314v1, Lemma 3.4), Beeson-Rosu, Laczkovich, Paliy, Zhang.  Formalization debt.
The angle computation (`cos alpha = 13/14`, `cos gamma = -1/2`, `alpha` irrational by Niven) is that of `BeesonZ61W.balance_real_witness_143`, repeated because that
proof is monolithic.  `witness_143`: on the 143-tiling (labelling `rho = addRight 2`) the hypotheses of `corner_counts_real` hold and its dichotomy holds (in fact
its second alternative: no gamma at a corner, as every target angle is acute).  `corner_types_numbers`: the numeric hypotheses of `corner_final` are satisfiable.
-/

namespace Erdos634.Draft.BeesonRF21

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Draft.BeesonZ22 Erdos634.Draft.BeesonZ61

theorem witness_143 :
    ∃ D : CongruentDissection 143, ∃ ρ : Equiv.Perm (Fin 3), mA D (ρ 2) = 2 * Real.pi / 3 ∧
      (∀ r : ℚ, mA D (ρ 0) ≠ (r : ℝ) * Real.pi) ∧
      (((∑ c, nk D (D.target.pts c) (ρ 2)) = 1 ∧ (∑ c, nk D (D.target.pts c) (ρ 0)) = 1 ∧ (∑ c, nk D (D.target.pts c) (ρ 1)) = 1 ∧
        ∀ c, nk D (D.target.pts c) (ρ 0) + nk D (D.target.pts c) (ρ 1) + nk D (D.target.pts c) (ρ 2) = 1) ∨
      ((∑ c, nk D (D.target.pts c) (ρ 2)) = 0 ∧ (∑ c, nk D (D.target.pts c) (ρ 0)) = 3 ∧ (∑ c, nk D (D.target.pts c) (ρ 1)) = 3)) := by
  obtain ⟨D, t1, t2, t3, m1, m2, m3⟩ := Erdos634.R143TilingBridge.r143_dissection_shape
  set P0 := D.model.pts 0; set P1 := D.model.pts 1; set P2 := D.model.pts 2
  have d01 : dist P0 P1 = 42 := by
    have := dist_nonneg (x := P0) (y := P1)
    nlinarith [sq_nonneg (dist P0 P1 - 42), sq_nonneg (dist P0 P1 + 42)]
  have d12 : dist P1 P2 = 70 := by
    have := dist_nonneg (x := P1) (y := P2)
    nlinarith [sq_nonneg (dist P1 P2 - 70), sq_nonneg (dist P1 P2 + 70)]
  have d20 : dist P2 P0 = 98 := by
    have := dist_nonneg (x := P2) (y := P0)
    nlinarith [sq_nonneg (dist P2 P0 - 98), sq_nonneg (dist P2 P0 + 98)]
  have d02 : dist P0 P2 = 98 := by rw [dist_comm]; exact d20
  have d21 : dist P2 P1 = 70 := by rw [dist_comm]; exact d12
  -- cos alpha = 13/14 where alpha = angle P0 P2 P1
  have lc1 := EuclideanGeometry.law_cos P0 P2 P1
  rw [d01, d02, d12] at lc1
  have cosα : Real.cos (EuclideanGeometry.angle P0 P2 P1) = 13 / 14 := by linarith
  have lc2 := EuclideanGeometry.law_cos P0 P1 P2
  rw [d02, d01, d21] at lc2
  have cosγ : Real.cos (EuclideanGeometry.angle P0 P1 P2) = -1 / 2 := by linarith
  have hγ : EuclideanGeometry.angle P0 P1 P2 = Real.pi * (2 / 3) := by
    have h23 : Real.cos (Real.pi * (2 / 3)) = -1 / 2 := by
      have := Real.cos_pi_sub (Real.pi / 3)
      rw [Real.cos_pi_div_three] at this
      rw [show Real.pi * (2 / 3) = Real.pi - Real.pi / 3 by ring, this]; norm_num
    apply Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩
    rw [cosγ, h23]
  set α := EuclideanGeometry.angle P0 P2 P1 with hαdef
  have hne : P0 ≠ P2 := by intro h; rw [h, dist_self] at d02; norm_num at d02
  have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (p₁ := P2) (p₂ := P0) P1 hne
  have hcomm : EuclideanGeometry.angle P1 P2 P0 = α := EuclideanGeometry.angle_comm _ _ _
  have hβ : EuclideanGeometry.angle P2 P0 P1 = Real.pi / 3 - α := by
    rw [hγ, hcomm] at hsum; linarith
  have hαirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi := by
    rintro ⟨r, hr⟩
    have h := niven_angle_eq (θ := α) ⟨r, hr⟩ ⟨13 / 14, by rw [cosα]; norm_num⟩
      ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    have c3 : Real.cos (Real.pi * (2 / 3)) = -1 / 2 := by
      have := Real.cos_pi_sub (Real.pi / 3)
      rw [Real.cos_pi_div_three] at this
      rw [show Real.pi * (2 / 3) = Real.pi - Real.pi / 3 by ring, this]; norm_num
    rcases h with h | h | h | h | h <;> rw [h] at cosα <;>
      simp [Real.cos_pi_div_three, Real.cos_pi_div_two, c3] at cosα <;> norm_num at cosα
  have e1 : (1 + 2 : Fin 3) = 0 := by decide
  have e2 : (2 + 2 : Fin 3) = 1 := by decide
  have e3 : (0 + 2 : Fin 3) = 2 := by decide
  have hmA2 : mA D 2 = α := by
    show EuclideanGeometry.angle (D.model.pts (2 + 1)) (D.model.pts 2) (D.model.pts (2 + 2)) = α
    have : (2 + 1 : Fin 3) = 0 := by decide
    rw [this, e2]
  have hmA1 : mA D 1 = Real.pi * (2 / 3) := by
    show EuclideanGeometry.angle (D.model.pts (1 + 1)) (D.model.pts 1) (D.model.pts (1 + 2)) = _
    have : (1 + 1 : Fin 3) = 2 := by decide
    rw [this, e1, ← hγ, EuclideanGeometry.angle_comm]
  have hmA1' : mA D 1 = 2 * Real.pi / 3 := by rw [hmA1]; ring
  have hρ0 : (Equiv.addRight (2 : Fin 3)) 0 = 2 := by decide
  have hρ2 : (Equiv.addRight (2 : Fin 3)) 2 = 1 := by decide
  have hirr : ∀ r : ℚ, mA D ((Equiv.addRight (2 : Fin 3)) 0) ≠ (r : ℝ) * Real.pi := by
    rw [hρ0, hmA2]; exact fun r hr => hαirr ⟨r, hr⟩
  have hγ' : mA D ((Equiv.addRight (2 : Fin 3)) 2) = 2 * Real.pi / 3 := by rw [hρ2]; exact hmA1'
  exact ⟨D, Equiv.addRight (2 : Fin 3), hγ', hirr, corner_counts_real D _ hγ' hirr⟩

/-- the hypotheses of `corner_types_real` are satisfiable on the numbers: three corners with two alpha/beta tiles each, three alpha and three beta in all. -/
theorem corner_types_numbers : ∃ x y : Fin 3 → ℕ, (∑ c, x c = 3) ∧ (∑ c, y c = 3) ∧ (∀ c, 2 ≤ x c + y c) ∧
    ((∀ c, x c = 1 ∧ y c = 1) ∨ ∃ c d e : Fin 3, c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ x c = 2 ∧ y c = 0 ∧ x d = 0 ∧ y d = 2 ∧ x e = 1 ∧ y e = 1) := by
  refine ⟨![2, 0, 1], ![0, 2, 1], by decide, by decide, by decide, Or.inr ⟨0, 1, 2, by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

#print axioms witness_143
#print axioms corner_types_numbers

end Erdos634.Draft.BeesonRF21
