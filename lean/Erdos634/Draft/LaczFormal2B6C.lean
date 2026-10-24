import Mathlib
import Erdos634.Draft.LaczFormal2B6B

/-!
# Laczkovich, DCG 48 (2012), Lemma 3.8, irregular right-triangle case, part C: the trigonometric instances `4/5`, `3/5`

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 3.8, p.341-342), Beeson-Zhang.
`lem38_case45`: `alpha = 2 pi/5`; `lem38_case35`: `alpha = 3 pi/10` (`mu = 3/5`, `alpha = s pi/(2 m)` with `m alpha = s pi/2`).
Conclusion in both: the two sides of the rectangle are an integer multiple of `sin alpha` and one of `cos alpha`.
-/

open scoped Classical

namespace Erdos634.Laczkovich.L2B6C

open Erdos634.Laczkovich.L2B6A Erdos634.Laczkovich.L2B6B

theorem cos_pi5_irr : Irrational (Real.cos (Real.pi / 5)) := by
  have hirr : Irrational (Real.sqrt 5) := by
    have := (Nat.Prime.irrational_sqrt (p := 5) (by norm_num)); simpa using this
  rintro ⟨q, hq⟩
  apply hirr
  refine ⟨4 * q - 1, ?_⟩
  have := Real.cos_pi_div_five
  push_cast
  linarith

theorem cos_2pi5_eq : Real.cos (2 * Real.pi / 5) = (((-1 : ℚ) : ℝ) + Real.sqrt 5) / 4 := by
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
  rw [this, Real.cos_two_mul, Real.cos_pi_div_five]
  push_cast
  linear_combination (1 / 8 : ℝ) * h5

theorem lem38_case45 (x y z u v w t : ℕ) (ht : 0 < t)
    (h : ((x : ℝ) * Real.cos (2 * Real.pi / 5) + y * Real.sin (2 * Real.pi / 5) + z) *
        ((u : ℝ) * Real.cos (2 * Real.pi / 5) + v * Real.sin (2 * Real.pi / 5) + w)
      = (t / 2) * Real.cos (2 * Real.pi / 5) * Real.sin (2 * Real.pi / 5)) :
    (x = 0 ∧ v = 0 ∧ z = 0 ∧ w = 0) ∨ (y = 0 ∧ u = 0 ∧ z = 0 ∧ w = 0) := by
  have hr : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hirr : Irrational (Real.sqrt 5) := by
    have := (Nat.Prime.irrational_sqrt (p := 5) (by norm_num)); simpa using this
  have hcpos : 0 < Real.cos (2 * Real.pi / 5) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hspos : 0 < Real.sin (2 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hcs : Real.cos (2 * Real.pi / 5) ^ 2 + Real.sin (2 * Real.pi / 5) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hc := cos_2pi5_eq
  have hirr_c : Irrational (Real.cos (2 * Real.pi / 5)) := by
    rintro ⟨q, hq⟩
    apply hirr
    refine ⟨4 * q + 1, ?_⟩
    rw [hc] at hq
    push_cast at hq ⊢
    linarith
  have hind : SinInd (Real.cos (2 * Real.pi / 5)) (Real.sin (2 * Real.pi / 5)) := by
    refine quad_core (-1) (Or.inr rfl) hc ?_
    have : Real.sin (2 * Real.pi / 5) ^ 2 = 1 - Real.cos (2 * Real.pi / 5) ^ 2 := by linarith
    rw [this, hc]; push_cast
    linear_combination (-1 / 16 : ℝ) * hr
  exact core345 hcpos hspos hcs hirr_c hind x y z u v w t ht h

theorem lem38_case35 (x y z u v w t : ℕ) (ht : 0 < t)
    (h : ((x : ℝ) * Real.cos (3 * Real.pi / 10) + y * Real.sin (3 * Real.pi / 10) + z) *
        ((u : ℝ) * Real.cos (3 * Real.pi / 10) + v * Real.sin (3 * Real.pi / 10) + w)
      = (t / 2) * Real.cos (3 * Real.pi / 10) * Real.sin (3 * Real.pi / 10)) :
    (x = 0 ∧ v = 0 ∧ z = 0 ∧ w = 0) ∨ (y = 0 ∧ u = 0 ∧ z = 0 ∧ w = 0) := by
  have hr : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have e1 : Real.cos (3 * Real.pi / 10) = Real.sin (Real.pi / 5) := by
    rw [← Real.cos_pi_div_two_sub]; congr 1; ring
  have e2 : Real.sin (3 * Real.pi / 10) = Real.cos (Real.pi / 5) := by
    rw [← Real.sin_pi_div_two_sub]; congr 1; ring
  rw [e1, e2] at h
  have hcpos : 0 < Real.cos (Real.pi / 5) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hspos : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hcs : Real.cos (Real.pi / 5) ^ 2 + Real.sin (Real.pi / 5) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hc : Real.cos (Real.pi / 5) = (((1 : ℚ) : ℝ) + Real.sqrt 5) / 4 := by
    rw [Real.cos_pi_div_five]; push_cast; ring
  have hind : SinInd (Real.cos (Real.pi / 5)) (Real.sin (Real.pi / 5)) := by
    refine quad_core 1 (Or.inl rfl) hc ?_
    have : Real.sin (Real.pi / 5) ^ 2 = 1 - Real.cos (Real.pi / 5) ^ 2 := by linarith
    rw [this, hc]; push_cast
    linear_combination (-1 / 16 : ℝ) * hr
  have := core345 hcpos hspos hcs cos_pi5_irr hind y x z v u w t ht (by linarith [h])
  rcases this with h | h
  · right; tauto
  · left; tauto

end Erdos634.Laczkovich.L2B6C

#print axioms Erdos634.Laczkovich.L2B6C.lem38_case45
#print axioms Erdos634.Laczkovich.L2B6C.lem38_case35
