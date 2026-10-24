-- Draft/LaczFormal4b.lean -- Laczkovich (Discrete Math 140 (1995)) Thm 4.1, ARITHMETIC part (pure real/integer arithmetic, no geometry):
--   `cramer_rat` : three integer equations a_i alpha + b_i beta + c_i gamma = w_i pi with nonzero determinant => alpha, beta, gamma are all rational multiples of pi
--                  ("the equations cannot be independent, because then alpha, beta, gamma would be rational multiples of pi").
--   `vtx_analysis` : the vertex equation `x alpha + y beta + z gamma = v pi` (x < z, v in {1,2}) next to `p alpha + q beta = pi` (p >= 3, p+q >= 4, q <= p)
--                  forces p = 3, 1 <= q <= 3 and (3 - q) beta + 3 gamma = 2 pi  (the printed "x = z - pk, y = z - qk, v = z - k").
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 4.1, proof), Beeson, Beeson-Zhang.
import Mathlib

namespace Erdos634.Draft.LaczFormal4

/-- Cramer: nonsingular integer system with right hand sides integer multiples of `pi` => unknowns are rational multiples of `pi`. -/
theorem cramer_rat (α β γ : ℝ) (a1 b1 c1 w1 a2 b2 c2 w2 a3 b3 c3 w3 : ℤ)
    (h1 : (a1 : ℝ) * α + b1 * β + c1 * γ = w1 * Real.pi)
    (h2 : (a2 : ℝ) * α + b2 * β + c2 * γ = w2 * Real.pi)
    (h3 : (a3 : ℝ) * α + b3 * β + c3 * γ = w3 * Real.pi)
    (hD : a1 * (b2 * c3 - b3 * c2) - b1 * (a2 * c3 - a3 * c2) + c1 * (a2 * b3 - a3 * b2) ≠ 0) :
    (∃ q : ℚ, α = q * Real.pi) ∧ (∃ q : ℚ, β = q * Real.pi) ∧ (∃ q : ℚ, γ = q * Real.pi) := by
  set D : ℤ := a1 * (b2 * c3 - b3 * c2) - b1 * (a2 * c3 - a3 * c2) + c1 * (a2 * b3 - a3 * b2) with hDdef
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have eα : (D : ℝ) * α = (w1 * (b2 * c3 - b3 * c2) - w2 * (b1 * c3 - b3 * c1) + w3 * (b1 * c2 - b2 * c1) : ℤ) * Real.pi := by
    push_cast [hDdef]
    linear_combination ((b2 : ℝ) * c3 - b3 * c2) * h1 - ((b1 : ℝ) * c3 - b3 * c1) * h2 + ((b1 : ℝ) * c2 - b2 * c1) * h3
  have eβ : (D : ℝ) * β = (-(w1 * (a2 * c3 - a3 * c2)) + w2 * (a1 * c3 - a3 * c1) - w3 * (a1 * c2 - a2 * c1) : ℤ) * Real.pi := by
    push_cast [hDdef]
    linear_combination (-((a2 : ℝ) * c3 - a3 * c2)) * h1 + ((a1 : ℝ) * c3 - a3 * c1) * h2 - ((a1 : ℝ) * c2 - a2 * c1) * h3
  have eγ : (D : ℝ) * γ = (w1 * (a2 * b3 - a3 * b2) - w2 * (a1 * b3 - a3 * b1) + w3 * (a1 * b2 - a2 * b1) : ℤ) * Real.pi := by
    push_cast [hDdef]
    linear_combination ((a2 : ℝ) * b3 - a3 * b2) * h1 - ((a1 : ℝ) * b3 - a3 * b1) * h2 + ((a1 : ℝ) * b2 - a2 * b1) * h3
  refine ⟨⟨((w1 * (b2 * c3 - b3 * c2) - w2 * (b1 * c3 - b3 * c1) + w3 * (b1 * c2 - b2 * c1) : ℤ) : ℚ) / D, ?_⟩,
          ⟨((-(w1 * (a2 * c3 - a3 * c2)) + w2 * (a1 * c3 - a3 * c1) - w3 * (a1 * c2 - a2 * c1) : ℤ) : ℚ) / D, ?_⟩,
          ⟨((w1 * (a2 * b3 - a3 * b2) - w2 * (a1 * b3 - a3 * b1) + w3 * (a1 * b2 - a2 * b1) : ℤ) : ℚ) / D, ?_⟩⟩
  · push_cast at eα ⊢; field_simp; first | linear_combination eα | linear_combination -eα
  · push_cast at eβ ⊢; field_simp; first | linear_combination eβ | linear_combination -eβ
  · push_cast at eγ ⊢; field_simp; first | linear_combination eγ | linear_combination -eγ

/-- The vertex equation analysis of Laczkovich's proof of Thm 4.1 (case `p >= 3`). -/
theorem vtx_analysis (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hs : α + β + γ = Real.pi)
    (hnot : ¬ ((∃ q : ℚ, α = q * Real.pi) ∧ (∃ q : ℚ, β = q * Real.pi) ∧ (∃ q : ℚ, γ = q * Real.pi)))
    (p q : ℕ) (hp3 : 3 ≤ p) (hqp : q ≤ p) (hp4 : 4 ≤ p + q)
    (hpq : (p : ℝ) * α + q * β = Real.pi)
    (x y z v : ℕ) (hv : v = 1 ∨ v = 2) (hxz : x < z)
    (hE : (x : ℝ) * α + y * β + z * γ = v * Real.pi) :
    p = 3 ∧ 1 ≤ q ∧ q ≤ 3 ∧ (((3 - q : ℕ) : ℝ) * β + 3 * γ = 2 * Real.pi) := by
  have hpi := Real.pi_pos
  -- Step 1: reduce to min(x,y) = 0.
  obtain ⟨x', y', z', v', hv', hxz', hE', hmin⟩ : ∃ x' y' z' v' : ℕ, (v' = 1 ∨ v' = 2) ∧ x' < z' ∧
      (x' : ℝ) * α + y' * β + z' * γ = v' * Real.pi ∧ (x' = 0 ∨ y' = 0) := by
    by_cases h0 : x = 0 ∨ y = 0
    · exact ⟨x, y, z, v, hv, hxz, hE, h0⟩
    · push Not at h0
      obtain ⟨hx0, hy0⟩ := h0
      have hz2 : 2 ≤ z := by omega
      have hxr : (1 : ℝ) ≤ x := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hx0
      have hyr : (1 : ℝ) ≤ y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hy0
      have hzr : (2 : ℝ) ≤ z := by exact_mod_cast hz2
      have hv2 : v = 2 := by
        rcases hv with h | h
        · exfalso
          subst h
          have hE1' : (x : ℝ) * α + y * β + z * γ = Real.pi := by simpa using hE
          have a1 := mul_le_mul_of_nonneg_right hxr hα.le
          have a2 := mul_le_mul_of_nonneg_right hyr hβ.le
          have a3 := mul_le_mul_of_nonneg_right hzr hγ.le
          linarith
        · exact h
      subst hv2
      have hE1 : ((x - 1 : ℕ) : ℝ) * α + ((y - 1 : ℕ) : ℝ) * β + ((z - 1 : ℕ) : ℝ) * γ = (1 : ℕ) * Real.pi := by
        push_cast [Nat.cast_sub (show 1 ≤ x by omega), Nat.cast_sub (show 1 ≤ y by omega), Nat.cast_sub (show 1 ≤ z by omega)]
        push_cast at hE
        linarith
      by_cases h1 : x - 1 = 0 ∨ y - 1 = 0
      · exact ⟨x - 1, y - 1, z - 1, 1, Or.inl rfl, by omega, hE1, h1⟩
      · exfalso
        push Not at h1
        have hx1 : (1 : ℝ) ≤ ((x - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h1.1
        have hy1 : (1 : ℝ) ≤ ((y - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h1.2
        have hz1 : (2 : ℝ) ≤ ((z - 1 : ℕ) : ℝ) := by
          have : 2 ≤ z - 1 := by omega
          exact_mod_cast this
        push_cast at hE1
        have a1 := mul_le_mul_of_nonneg_right hx1 hα.le
        have a2 := mul_le_mul_of_nonneg_right hy1 hβ.le
        have a3 := mul_le_mul_of_nonneg_right hz1 hγ.le
        linarith
  -- Step 2: the determinant vanishes (otherwise everything is rational).
  have hp0 : 0 < p := by omega
  have hdet : ((q : ℤ) * z' - p * z' + p * y' - q * x') = 0 := by
    by_contra hne
    apply hnot
    refine cramer_rat α β γ 1 1 1 1 p q 0 1 x' y' z' v' ?_ ?_ ?_ ?_
    · push_cast; linarith
    · push_cast; linarith
    · push_cast; linarith
    · intro h0; apply hne; linarith
  -- Step 3: v - z relation.
  have hrel : ((p : ℤ) * v' - p * z' - (x' - z')) = 0 := by
    have e : (((p : ℝ) * v' - p * z' - (x' - z') : ℝ)) * Real.pi = 0 := by
      have hdetR : (q : ℝ) * z' - p * z' + p * y' - q * x' = 0 := by exact_mod_cast hdet
      have h3 : (p : ℝ) * (x' * α + y' * β + z' * γ) - p * z' * (α + β + γ) - ((x' : ℝ) - z') * (p * α + q * β)
          = (p * y' - p * z' - ((x' : ℝ) - z') * q) * β := by ring
      have h4 : (p * y' - p * z' - ((x' : ℝ) - z') * q) = 0 := by linarith
      rw [h4, zero_mul, hE', hs, hpq] at h3
      linarith
    have := (mul_eq_zero.1 e).resolve_right hpi.ne'
    exact_mod_cast this
  -- Step 4: integer analysis, k = z' - v'.
  have hpZ : (3 : ℤ) ≤ p := by exact_mod_cast hp3
  have hqpZ : (q : ℤ) ≤ p := by exact_mod_cast hqp
  have hq0 : (0 : ℤ) ≤ q := by positivity
  have hx : (x' : ℤ) - z' = p * (v' - z') := by linarith
  have hy : (y' : ℤ) - z' = q * (v' - z') := by
    have h1 : (p : ℤ) * (y' - z') = q * (x' - z') := by linarith [hdet]
    have : (p : ℤ) * (y' - z') = p * (q * (v' - z')) := by rw [h1, hx]; ring
    exact mul_left_cancel₀ (by exact_mod_cast hp0.ne') this
  obtain ⟨k, hkdef⟩ : ∃ k : ℤ, k = (z' : ℤ) - v' := ⟨_, rfl⟩
  have hk : 0 < k := by
    by_contra hh
    push Not at hh
    have h1 : (0 : ℤ) ≤ p * (-k) := mul_nonneg (by linarith) (by linarith)
    have h2 : (x' : ℤ) < z' := by exact_mod_cast hxz'
    have : (x' : ℤ) - z' = p * (-k) := by rw [hx, hkdef]; ring
    linarith
  have hx0 : x' = 0 := by
    have hxk : (x' : ℤ) - z' = -(p * k) := by rw [hx, hkdef]; ring
    have hyk : (y' : ℤ) - z' = -(q * k) := by rw [hy, hkdef]; ring
    have hpk0 : (0 : ℤ) ≤ (p - q) * k := mul_nonneg (by linarith) hk.le
    rcases hmin with h | h
    · exact h
    · have hy0 : (y' : ℤ) = 0 := by exact_mod_cast h
      have hx0' : (x' : ℤ) ≤ 0 := by nlinarith
      have : (0 : ℤ) ≤ x' := by positivity
      omega
  have hz : (z' : ℤ) = p * k := by
    have hxk : (x' : ℤ) - z' = -(p * k) := by rw [hx, hkdef]; ring
    rw [hx0] at hxk; push_cast at hxk; linarith
  have hvk : (v' : ℤ) = (p - 1) * k := by linarith [hz, hkdef]
  have h2k : 2 * k ≤ (p - 1) * k := mul_le_mul_of_nonneg_right (by linarith) hk.le
  have hv'le : (v' : ℤ) ≤ 2 := by rcases hv' with h | h <;> simp [h]
  have hk1 : k = 1 := by linarith
  have hpk : (p : ℤ) = 3 := by
    subst hk1
    have : (p : ℤ) - 1 ≤ 2 := by linarith
    linarith
  have hv2 : v' = 2 := by
    subst hk1
    have : (v' : ℤ) = 2 := by rw [hvk, hpk]; norm_num
    exact_mod_cast this
  subst hv2
  have hp3e : p = 3 := by exact_mod_cast hpk
  subst hp3e
  have hz3 : (z' : ℤ) = 3 := by rw [hz, hpk, hk1]; norm_num
  have hy3 : (y' : ℤ) = 3 - q := by
    have hyk : (y' : ℤ) - z' = -(q * k) := by rw [hy, hkdef]; ring
    rw [hk1] at hyk; linarith
  have hq1 : 1 ≤ q := by omega
  have hq3 : q ≤ 3 := by omega
  refine ⟨rfl, hq1, hq3, ?_⟩
  have hz3' : z' = 3 := by exact_mod_cast hz3
  have hy3' : y' = 3 - q := by omega
  subst hz3' hy3'
  rw [hx0] at hE'
  push_cast at hE' ⊢
  linarith

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.cramer_rat
#print axioms Erdos634.Draft.LaczFormal4.vtx_analysis
