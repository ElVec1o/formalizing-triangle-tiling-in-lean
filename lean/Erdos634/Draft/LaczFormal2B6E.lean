import Mathlib
import Erdos634.Draft.LaczFormal2B6D

/-!
# Laczkovich, DCG 48 (2012), Lemma 3.8, irregular right-triangle case, part E: `SinInd` for the cubic field, and `s/m = 4/7`

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 3.8, p.341-342), Beeson-Zhang.
`cubic_sinInd`: `SinInd c s` for a real root `c` of `8X^3 + 4X^2 - 4X - 1` and `s^2 = 1 - c^2`.  `lem38_case47` (`alpha = 2 pi/7`).
-/

open scoped Classical
open Polynomial

namespace Erdos634.Laczkovich.L2B6E

open Erdos634.Laczkovich.L2B6A Erdos634.Laczkovich.L2B6D

/-- the (rational) norm form of `a0 + a1 c + a2 c^2` over the three conjugates. -/
noncomputable def nu (a0 a1 a2 : ℚ) : ℚ :=
  a0 ^ 3 - a0 ^ 2 * a1 / 2 + 5 * a0 ^ 2 * a2 / 4 - a0 * a1 ^ 2 / 2 - a0 * a1 * a2 / 8 + 3 * a0 * a2 ^ 2 / 8
    + a1 ^ 3 / 8 - a1 ^ 2 * a2 / 16 - a1 * a2 ^ 2 / 16 + a2 ^ 3 / 64

theorem norm_eq {x : ℝ} (hx : 8 * x ^ 3 + 4 * x ^ 2 - 4 * x - 1 = 0) (a0 a1 a2 : ℚ) :
    ((a0 : ℝ) + a1 * x + a2 * x ^ 2) * ((a0 : ℝ) + a1 * (2 * x ^ 2 - 1) + a2 * (2 * x ^ 2 - 1) ^ 2) *
      ((a0 : ℝ) + a1 * (-2 * x ^ 2 - x + 1 / 2) + a2 * (-2 * x ^ 2 - x + 1 / 2) ^ 2) = (nu a0 a1 a2 : ℝ) := by
  unfold nu
  push_cast
  linear_combination (((a0 : ℝ) ^ 2 * a2 * x - a0 * a1 ^ 2 * x / 2 + 3 * a0 * a1 * a2 * x ^ 2 / 2 + a0 * a1 * a2 * x / 4
    - 3 * a0 * a1 * a2 / 8 + 2 * a0 * a2 ^ 2 * x ^ 5 + a0 * a2 ^ 2 * x ^ 4 - a0 * a2 ^ 2 * x ^ 3
    - 3 * a0 * a2 ^ 2 * x ^ 2 / 4 + a0 * a2 ^ 2 * x / 2 + a0 * a2 ^ 2 / 8 - a1 ^ 3 * x ^ 2 / 2 + a1 ^ 3 / 8
    + a1 ^ 2 * a2 * x ^ 2 / 4 - a1 ^ 2 * a2 / 16 + 2 * a1 * a2 ^ 2 * x ^ 6 + a1 * a2 ^ 2 * x ^ 5
    - 3 * a1 * a2 ^ 2 * x ^ 4 / 2 - a1 * a2 ^ 2 * x ^ 3 / 2 + a1 * a2 ^ 2 * x ^ 2 / 2 - a1 * a2 ^ 2 / 16
    + 2 * a2 ^ 3 * x ^ 7 + a2 ^ 3 * x ^ 6 - 2 * a2 ^ 3 * x ^ 5 - 3 * a2 ^ 3 * x ^ 4 / 4 + 5 * a2 ^ 3 * x ^ 3 / 8
    + a2 ^ 3 * x ^ 2 / 16 - a2 ^ 3 * x / 16 + a2 ^ 3 / 64)) * hx

theorem prod_eq {x : ℝ} (hx : 8 * x ^ 3 + 4 * x ^ 2 - 4 * x - 1 = 0) :
    (1 - x ^ 2) * (1 - (2 * x ^ 2 - 1) ^ 2) * (1 - (-2 * x ^ 2 - x + 1 / 2) ^ 2) = 7 / 64 := by
  linear_combination (-2 * x ^ 7 - x ^ 6 + 4 * x ^ 5 + 7 * x ^ 4 / 4 - 13 * x ^ 3 / 8 - 13 * x ^ 2 / 16 - 7 * x / 16
    + 7 / 64) * hx

theorem conj2 {x : ℝ} (hx : 8 * x ^ 3 + 4 * x ^ 2 - 4 * x - 1 = 0) :
    8 * (2 * x ^ 2 - 1) ^ 3 + 4 * (2 * x ^ 2 - 1) ^ 2 - 4 * (2 * x ^ 2 - 1) - 1 = 0 := by
  linear_combination (8 * x ^ 3 - 4 * x ^ 2 - 4 * x + 1) * hx

theorem conj3 {x : ℝ} (hx : 8 * x ^ 3 + 4 * x ^ 2 - 4 * x - 1 = 0) :
    8 * (-2 * x ^ 2 - x + 1 / 2) ^ 3 + 4 * (-2 * x ^ 2 - x + 1 / 2) ^ 2 - 4 * (-2 * x ^ 2 - x + 1 / 2) - 1 = 0 := by
  linear_combination (-8 * x ^ 3 - 8 * x ^ 2 + 2 * x + 1) * hx

theorem cubic_sinInd {c s : ℝ} (hc : 8 * c ^ 3 + 4 * c ^ 2 - 4 * c - 1 = 0) (hs2 : s ^ 2 = 1 - c ^ 2) :
    SinInd c s := by
  intro a0 a1 a2 b0 b1 b2 h
  by_cases hB : b0 = 0 ∧ b1 = 0 ∧ b2 = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hB
    simp at h ⊢
    exact h
  · exfalso
    have hc2 := conj2 hc
    have hc3 := conj3 hc
    have e1 : ((a0 : ℝ) + a1 * c + a2 * c ^ 2) ^ 2 = ((b0 : ℝ) + b1 * c + b2 * c ^ 2) ^ 2 * (1 - c ^ 2) := by
      have : (a0 : ℝ) + a1 * c + a2 * c ^ 2 = -(((b0 : ℝ) + b1 * c + b2 * c ^ 2) * s) := by linarith
      rw [this, ← hs2]; ring
    have e2 := transfer hc hc2 a0 a1 a2 b0 b1 b2 e1
    have e3 := transfer hc hc3 a0 a1 a2 b0 b1 b2 e1
    set c2 : ℝ := 2 * c ^ 2 - 1 with hc2d
    set c3 : ℝ := -2 * c ^ 2 - c + 1 / 2 with hc3d
    have nA := norm_eq hc a0 a1 a2
    have nB := norm_eq hc b0 b1 b2
    have hp := prod_eq hc
    have key : ((nu a0 a1 a2 : ℚ) : ℝ) ^ 2 = ((nu b0 b1 b2 : ℚ) : ℝ) ^ 2 * (7 / 64) := by
      rw [← nA, ← nB, ← hp]
      calc (((a0 : ℝ) + a1 * c + a2 * c ^ 2) * ((a0 : ℝ) + a1 * c2 + a2 * c2 ^ 2) * ((a0 : ℝ) + a1 * c3 + a2 * c3 ^ 2)) ^ 2
          = ((a0 : ℝ) + a1 * c + a2 * c ^ 2) ^ 2 * ((a0 : ℝ) + a1 * c2 + a2 * c2 ^ 2) ^ 2 *
              ((a0 : ℝ) + a1 * c3 + a2 * c3 ^ 2) ^ 2 := by ring
        _ = _ := by rw [e1, e2, e3]; ring
    have key' : (nu a0 a1 a2) ^ 2 = (nu b0 b1 b2) ^ 2 * (7 / 64) := by
      apply Rat.cast_injective (α := ℝ)
      push_cast
      linarith [key]
    by_cases hn : nu b0 b1 b2 = 0
    · have hprod : ((b0 : ℝ) + b1 * c + b2 * c ^ 2) * ((b0 : ℝ) + b1 * c2 + b2 * c2 ^ 2) *
          ((b0 : ℝ) + b1 * c3 + b2 * c3 ^ 2) = 0 := by rw [nB, hn]; simp
      rcases mul_eq_zero.mp hprod with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact hB (by simpa using indep_root hc b0 b1 b2 h1)
        · exact hB (by simpa using indep_root hc2 b0 b1 b2 h2)
      · exact hB (by simpa using indep_root hc3 b0 b1 b2 h3)
    · apply no_sq7 (8 * nu a0 a1 a2 / nu b0 b1 b2)
      field_simp
      linarith

theorem cos_2pi7_root : 8 * Real.cos (2 * Real.pi / 7) ^ 3 + 4 * Real.cos (2 * Real.pi / 7) ^ 2
    - 4 * Real.cos (2 * Real.pi / 7) - 1 = 0 := by
  set θ := 2 * Real.pi / 7 with hθ
  have h4 : Real.cos (2 * (2 * θ)) = Real.cos (3 * θ) := by
    have : 2 * (2 * θ) = 2 * Real.pi - 3 * θ := by rw [hθ]; ring
    rw [this, Real.cos_two_pi_sub]
  rw [Real.cos_two_mul (2 * θ), Real.cos_two_mul θ, Real.cos_three_mul] at h4
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by rw [hθ]; linarith [Real.pi_pos])
    (by rw [hθ]; linarith [Real.pi_pos])
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by rw [hθ]; linarith [Real.pi_pos],
    by rw [hθ]; linarith [Real.pi_pos]⟩
  have hcs := Real.cos_sq_add_sin_sq θ
  have hlt : Real.cos θ < 1 := by nlinarith [mul_pos hs hs]
  have hfac : (Real.cos θ - 1) * (8 * Real.cos θ ^ 3 + 4 * Real.cos θ ^ 2 - 4 * Real.cos θ - 1) = 0 := by
    linear_combination h4
  rcases mul_eq_zero.mp hfac with h | h
  · linarith
  · exact h

theorem lem38_case47 (x y z u v w t : ℕ) (ht : 0 < t)
    (h : ((x : ℝ) * Real.cos (2 * Real.pi / 7) + y * Real.sin (2 * Real.pi / 7) + z) *
        ((u : ℝ) * Real.cos (2 * Real.pi / 7) + v * Real.sin (2 * Real.pi / 7) + w)
      = (t / 2) * Real.cos (2 * Real.pi / 7) * Real.sin (2 * Real.pi / 7)) :
    (x = 0 ∧ v = 0 ∧ z = 0 ∧ w = 0) ∨ (y = 0 ∧ u = 0 ∧ z = 0 ∧ w = 0) := by
  have hcpos : 0 < Real.cos (2 * Real.pi / 7) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hspos : 0 < Real.sin (2 * Real.pi / 7) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hcs : Real.cos (2 * Real.pi / 7) ^ 2 + Real.sin (2 * Real.pi / 7) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hroot := cos_2pi7_root
  have hirr : Irrational (Real.cos (2 * Real.pi / 7)) := by
    rintro ⟨q, hq⟩
    have := indep_root hroot (-q) 1 0 (by push_cast; rw [hq]; ring)
    exact one_ne_zero this.2.1
  have hind : SinInd (Real.cos (2 * Real.pi / 7)) (Real.sin (2 * Real.pi / 7)) :=
    cubic_sinInd hroot (by linarith)
  exact core345 hcpos hspos hcs hirr hind x y z u v w t ht h

end Erdos634.Laczkovich.L2B6E

#print axioms Erdos634.Laczkovich.L2B6E.cubic_sinInd
#print axioms Erdos634.Laczkovich.L2B6E.lem38_case47
