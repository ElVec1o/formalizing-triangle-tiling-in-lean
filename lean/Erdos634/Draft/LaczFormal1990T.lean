import Mathlib

/-!
# Laczkovich, DCG 48 (2012), Lemma 3.9 (B4), part T: arithmetic in `Q(sqrt n)`

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 3.9), Beeson-Zhang.
`closure_sqrt_le` (elements of `closure {sqrt n}` are `p + q sqrt n`, `p q` rational, for irrational `sqrt n`),
`sin_pi8_not_mem`, `cos_pi8_not_mem` (sin and cos of `pi/8` are not in `Q(sqrt 2)`: the degree-4 fact used in the first triple).
-/

namespace Erdos634.Laczkovich.L1990T

/-- `a + b * s = 0` with `s` irrational and `a b` rational forces `a = b = 0`. -/
theorem rat_irr {s : ℝ} (hs : Irrational s) {a b : ℚ} (h : (a : ℝ) + b * s = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb; simp at h; exact ⟨by exact_mod_cast h, rfl⟩
  · exfalso
    apply hs
    refine ⟨-a / b, ?_⟩
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    push_cast
    field_simp
    linarith

/-- elements of `ℚ(√n)`. -/
def QS (n : ℕ) : Set ℝ := {x | ∃ p q : ℚ, x = p + q * Real.sqrt n}

theorem closure_sqrt_le (n : ℕ) (hirr : Irrational (Real.sqrt n)) :
    (Subfield.closure {Real.sqrt n} : Subfield ℝ).carrier ⊆ QS n := by
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  let S : Subfield ℝ :=
    { carrier := QS n
      mul_mem' := by
        rintro _ _ ⟨p, q, rfl⟩ ⟨p', q', rfl⟩
        refine ⟨p * p' + q * q' * n, p * q' + q * p', ?_⟩
        push_cast
        have := hsq
        linear_combination (q * q' : ℝ) * this
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨p, q, rfl⟩ ⟨p', q', rfl⟩
        exact ⟨p + p', q + q', by push_cast; ring⟩
      zero_mem' := ⟨0, 0, by simp⟩
      neg_mem' := by
        rintro _ ⟨p, q, rfl⟩
        exact ⟨-p, -q, by push_cast; ring⟩
      inv_mem' := by
        rintro x ⟨p, q, rfl⟩
        by_cases h0 : (p : ℝ) + q * Real.sqrt n = 0
        · rw [h0]; exact ⟨0, 0, by simp⟩
        · have hden : (p : ℚ) ^ 2 - n * q ^ 2 ≠ 0 := by
            intro hd
            by_cases hq : q = 0
            · subst hq
              have hp : p = 0 := by
                have : (p : ℚ) ^ 2 = 0 := by simpa using hd
                exact pow_eq_zero_iff (two_ne_zero) |>.mp this
              exact h0 (by simp [hp])
            · apply hirr
              have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
              have hd' : ((p : ℝ)) ^ 2 = n * (q : ℝ) ^ 2 := by
                exact_mod_cast (by linear_combination hd : (p : ℚ) ^ 2 = n * q ^ 2)
              have h1 : ((p : ℝ) / q) ^ 2 = n := by field_simp; linarith
              have h2 : Real.sqrt n = |(p : ℝ) / q| := by
                rw [← h1, Real.sqrt_sq_eq_abs]
              refine ⟨|p / q|, ?_⟩
              push_cast
              rw [h2]
          refine ⟨p / (p ^ 2 - n * q ^ 2), -q / (p ^ 2 - n * q ^ 2), ?_⟩
          have hden' : ((p : ℝ) ^ 2 - n * (q : ℝ) ^ 2) ≠ 0 := by exact_mod_cast hden
          push_cast
          have key : ((p : ℝ) + q * Real.sqrt n) * (p / (p ^ 2 - n * q ^ 2) + -q / (p ^ 2 - n * q ^ 2) * Real.sqrt n) = 1 := by
            calc ((p : ℝ) + q * Real.sqrt n) * (p / (p ^ 2 - n * q ^ 2) + -q / (p ^ 2 - n * q ^ 2) * Real.sqrt n)
                = ((p : ℝ) ^ 2 - q ^ 2 * (Real.sqrt n * Real.sqrt n)) / (p ^ 2 - n * q ^ 2) := by ring
              _ = ((p : ℝ) ^ 2 - n * q ^ 2) / (p ^ 2 - n * q ^ 2) := by rw [hsq]; ring
              _ = 1 := div_self hden'
          exact (eq_inv_of_mul_eq_one_right key).symm }
  intro x hx
  have : Subfield.closure {Real.sqrt n} ≤ S :=
    Subfield.closure_le.mpr (by rintro _ rfl; exact ⟨0, 1, by simp⟩)
  exact this hx


theorem no_sq_pm (ε : ℚ) (hε : ε = 1 ∨ ε = -1) (p q : ℚ)
    (h : ((p : ℝ) + q * Real.sqrt 2) ^ 2 = (2 + ε * Real.sqrt 2) / 4) : False := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h1 : ((p ^ 2 + 2 * q ^ 2 - 1 / 2 : ℚ) : ℝ) + ((2 * p * q - ε / 4 : ℚ) : ℝ) * Real.sqrt 2 = 0 := by
    push_cast
    nlinarith [hs]
  obtain ⟨e1, e2⟩ := rat_irr irrational_sqrt_two h1
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hr : (4 * (p ^ 2 - 2 * q ^ 2) : ℚ) ^ 2 = 2 := by
    have h3 : p ^ 2 + 2 * q ^ 2 = 1 / 2 := by linarith
    have h4 : 2 * p * q = ε / 4 := by linarith
    have : (p ^ 2 - 2 * q ^ 2) ^ 2 = (p ^ 2 + 2 * q ^ 2) ^ 2 - 2 * (2 * p * q) ^ 2 := by ring
    have h5 : (ε / 4) ^ 2 = 1 / 16 := by rw [div_pow, hε2]; norm_num
    rw [mul_pow, this, h3, h4, h5]; norm_num
  have : Real.sqrt 2 = |((4 * (p ^ 2 - 2 * q ^ 2) : ℚ) : ℝ)| := by
    rw [← Real.sqrt_sq_eq_abs]
    congr 1
    exact_mod_cast hr.symm
  exact irrational_sqrt_two ⟨|4 * (p ^ 2 - 2 * q ^ 2)|, by push_cast; rw [this]; push_cast; rfl⟩

theorem sin_pi8_sq : Real.sin (Real.pi / 8) ^ 2 = (2 + (-1 : ℚ) * Real.sqrt 2) / 4 := by
  rw [Real.sin_sq_eq_half_sub, show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four]
  push_cast; ring

theorem cos_pi8_sq : Real.cos (Real.pi / 8) ^ 2 = (2 + (1 : ℚ) * Real.sqrt 2) / 4 := by
  rw [Real.cos_sq, show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four]
  push_cast; ring

theorem sin_pi8_not_mem : Real.sin (Real.pi / 8) ∉ (Subfield.closure {Real.sqrt 2} : Subfield ℝ) := by
  intro h
  have hirr : Irrational (Real.sqrt (2 : ℕ)) := by simpa using irrational_sqrt_two
  have h' : Real.sin (Real.pi / 8) ∈ (Subfield.closure {Real.sqrt (2:ℕ)} : Subfield ℝ).carrier := by
    have e : ((2:ℕ):ℝ) = 2 := by norm_num
    rw [e]; exact h
  obtain ⟨p, q, hpq⟩ := closure_sqrt_le 2 hirr h'
  have := sin_pi8_sq
  rw [hpq] at this
  exact no_sq_pm (-1) (Or.inr rfl) p q (by simpa using this)

theorem cos_pi8_not_mem : Real.cos (Real.pi / 8) ∉ (Subfield.closure {Real.sqrt 2} : Subfield ℝ) := by
  intro h
  have hirr : Irrational (Real.sqrt (2 : ℕ)) := by simpa using irrational_sqrt_two
  have h' : Real.cos (Real.pi / 8) ∈ (Subfield.closure {Real.sqrt (2:ℕ)} : Subfield ℝ).carrier := by
    have e : ((2:ℕ):ℝ) = 2 := by norm_num
    rw [e]; exact h
  obtain ⟨p, q, hpq⟩ := closure_sqrt_le 2 hirr h'
  have := cos_pi8_sq
  rw [hpq] at this
  exact no_sq_pm 1 (Or.inl rfl) p q (by simpa using this)

end Erdos634.Laczkovich.L1990T
