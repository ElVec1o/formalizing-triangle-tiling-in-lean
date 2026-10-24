import Mathlib
import Erdos634.Draft.LaczFormal2B6C
import Erdos634.Draft.LaczFormal2B6E

/-!
# Laczkovich, DCG 48 (2012), Lemma 3.8, irregular right-triangle case, part F: the scale-free arithmetic assembly

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 3.8, p.341-342), Beeson-Zhang.
`Core38 alpha`: the printed core for `(cos alpha, sin alpha)`.  Instances for `alpha = 3pi/8, 3pi/10, 2pi/5, 2pi/7`
(`core38_3pi8`, `core38_3pi10`, `core38_2pi5`, `core38_2pi7`).  `assemble`: tile legs `h sin alpha`, `h cos alpha`, hypotenuse `h`,
rectangle sides `W, H` non-negative integer combinations of the three, area `W H = N (h sin alpha)(h cos alpha)/2`  ==>
`W = a (h sin alpha), H = b (h cos alpha)` or `W = a (h cos alpha), H = b (h sin alpha)` with `a, b > 0`.
`assemble_pi3` is the case `alpha = pi/3`, where the hypotenuse is `2 (h cos alpha)`.
-/

open scoped Classical

namespace Erdos634.Laczkovich.L2B6F

open Erdos634.Laczkovich.Combi2

def Core38 (α : ℝ) : Prop :=
  ∀ x y z u v w t : ℕ, 0 < t →
    ((x : ℝ) * Real.cos α + y * Real.sin α + z) * ((u : ℝ) * Real.cos α + v * Real.sin α + w)
      = (t / 2) * Real.cos α * Real.sin α →
    (x = 0 ∧ v = 0 ∧ z = 0 ∧ w = 0) ∨ (y = 0 ∧ u = 0 ∧ z = 0 ∧ w = 0)

theorem core38_3pi10 : Core38 (3 * Real.pi / 10) := fun x y z u v w t ht h =>
  L2B6C.lem38_case35 x y z u v w t ht h

theorem core38_2pi5 : Core38 (2 * Real.pi / 5) := fun x y z u v w t ht h =>
  L2B6C.lem38_case45 x y z u v w t ht h

theorem core38_2pi7 : Core38 (2 * Real.pi / 7) := fun x y z u v w t ht h =>
  L2B6E.lem38_case47 x y z u v w t ht h

theorem core38_3pi8 : Core38 (3 * Real.pi / 8) := by
  intro x y z u v w t ht h
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hcpos : 0 < Real.cos (3 * Real.pi / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hspos : 0 < Real.sin (3 * Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hcs : Real.cos (3 * Real.pi / 8) ^ 2 + Real.sin (3 * Real.pi / 8) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hc2 : Real.cos (3 * Real.pi / 8) ^ 2 = (2 - Real.sqrt 2) / 4 := by
    rw [Real.cos_sq]
    have : 2 * (3 * Real.pi / 8) = Real.pi - Real.pi / 4 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_four]
    ring
  have hs : Real.sin (3 * Real.pi / 8) = (Real.sqrt 2 + 1) * Real.cos (3 * Real.pi / 8) := by
    have hsq : Real.sin (3 * Real.pi / 8) ^ 2 = ((Real.sqrt 2 + 1) * Real.cos (3 * Real.pi / 8)) ^ 2 := by
      have e : Real.sin (3 * Real.pi / 8) ^ 2 = 1 - Real.cos (3 * Real.pi / 8) ^ 2 := by linarith
      rw [e, mul_pow, hc2]
      linear_combination (Real.sqrt 2 / 4) * hs2
    exact (sq_eq_sq₀ hspos.le (by positivity)).mp hsq
  have hA : x + y + z ≠ 0 := by
    intro h0
    have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    have hz : z = 0 := by omega
    subst hx; subst hy; subst hz
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, mul_zero] at h
    have : (0 : ℝ) < (t / 2) * Real.cos (3 * Real.pi / 8) * Real.sin (3 * Real.pi / 8) := by positivity
    linarith
  have hB : u + v + w ≠ 0 := by
    intro h0
    have hx : u = 0 := by omega
    have hy : v = 0 := by omega
    have hz : w = 0 := by omega
    subst hx; subst hy; subst hz
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, mul_zero] at h
    have : (0 : ℝ) < (t / 2) * Real.cos (3 * Real.pi / 8) * Real.sin (3 * Real.pi / 8) := by positivity
    linarith
  exact lem38_case34 hcpos hc2 hs x y z u v w t ht hA hB h

end Erdos634.Laczkovich.L2B6F

#print axioms Erdos634.Laczkovich.L2B6F.core38_3pi8
#print axioms Erdos634.Laczkovich.L2B6F.core38_2pi7
