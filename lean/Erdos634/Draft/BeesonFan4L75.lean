import Erdos634.Draft.BeesonFan3L75

/-!
# VertexFan 4, part 6: Beeson Lemma 7.5, Case 2 (`x y = 0`), arithmetic and real-dissection form

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Lemma 7.5), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Printed Case 2 shows `y = w = 0` (`a = x lambda`, `b = z lambda`), then `r = 0` (no `c` edge on `AB`) and `s = t = 0` (`AC` is all `c` edges),
using two facts about the corner tiles: (F_B) the tile at `B` has its `b` or `c` edge on `AB`, i.e. `q != 0 or r != 0`; (F_A) the tile at `A`
does not have a `b` edge on `AC`, i.e. `s != 0 or u != 0`.  `l75_case2_free` is the arithmetic with F_B, F_A as hypotheses.
-/

open Erdos634.BeesonMap24b

namespace Erdos634.BeesonFan4

theorem nat_mul_eq_zero_of_sum {y w : ℚ} (hy : 0 ≤ y) (hw : 0 ≤ w) {p q : ℕ} (h : (p : ℚ) * y + q * w = 0) :
    (p : ℚ) * y = 0 ∧ (q : ℚ) * w = 0 := by
  have h1 : 0 ≤ (p : ℚ) * y := mul_nonneg (Nat.cast_nonneg p) hy
  have h2 : 0 ≤ (q : ℚ) * w := mul_nonneg (Nat.cast_nonneg q) hw
  exact ⟨by linarith, by linarith⟩

theorem l75_case2_free {lam a b : ℝ} {N : ℕ} (hirr : Irrational lam) (hlam0 : 0 < lam) (hlam : 2 * lam ^ 2 = N)
    {x y z w : ℚ} (ha : a = x * lam + y) (hb : b = z * lam + w) (ha0 : 0 < a) (hb0 : 0 < b) (hab : a ^ 2 + b ^ 2 = 1)
    (hxy0 : x * y = 0) {p q r s t u : ℕ} (hAB : lam = p * a + q * b + r)
    (hAC : 2 * a * lam = s * a + t * b + u) (hFB : q ≠ 0 ∨ r ≠ 0) (hFA : s ≠ 0 ∨ u ≠ 0) :
    y = 0 ∧ w = 0 ∧ r = 0 ∧ s = 0 ∧ t = 0 := by
  have e1 : ((p * y + q * w + r : ℚ) : ℝ) + ((p * x + q * z - 1 : ℚ) : ℝ) * lam = 0 := by
    push_cast
    rw [ha, hb] at hAB
    linarith
  obtain ⟨h1, h1'⟩ := irr_lin hirr _ _ e1
  have e2 : (((x ^ 2 + z ^ 2) * ((N : ℚ) / 2) + y ^ 2 + w ^ 2 - 1 : ℚ) : ℝ)
      + ((2 * (x * y + z * w) : ℚ) : ℝ) * lam = 0 := by
    push_cast
    rw [ha, hb] at hab
    linear_combination hab + (-((x : ℝ) ^ 2 + (z : ℝ) ^ 2) / 2) * hlam
  obtain ⟨-, h2⟩ := irr_lin hirr _ _ e2
  have hzw : z * w = 0 := by linarith
  have hlam2 : lam ^ 2 = (N : ℝ) / 2 := by linarith
  -- positivity transfer
  have hq_ha : ∀ {c : ℝ} {x y : ℚ}, 0 < c → c = x * lam + y → x = 0 → 0 < y := by
    intro c x y hc h hx
    have : (0 : ℝ) < y := by rw [h, hx] at hc; simpa using hc
    exact_mod_cast this
  -- the key dichotomy: y = 0 and w = 0
  have hyw : y = 0 ∧ w = 0 := by
    rcases mul_eq_zero.mp hxy0 with hx | hy
    · -- x = 0: a = y > 0
      exfalso
      have hypos : 0 < y := hq_ha ha0 ha hx
      by_cases hz : z = 0
      · have hwpos : 0 < w := hq_ha hb0 hb hz
        have h1' : (p : ℚ) * y + q * w = - r := by linarith
        have hnn : (p : ℚ) * y + q * w ≥ 0 := by
          have := mul_nonneg (Nat.cast_nonneg (α := ℚ) p) hypos.le
          have := mul_nonneg (Nat.cast_nonneg (α := ℚ) q) hwpos.le
          linarith
        have hr0 : (r : ℚ) = 0 := by have := Nat.cast_nonneg (α := ℚ) r; linarith
        have h0 : (p : ℚ) * y + q * w = 0 := by linarith
        obtain ⟨hp, hq⟩ := nat_mul_eq_zero_of_sum hypos.le hwpos.le h0
        have hp0 : p = 0 := by
          rcases mul_eq_zero.mp hp with h | h
          · exact_mod_cast h
          · exact absurd h hypos.ne'
        have hq0 : q = 0 := by
          rcases mul_eq_zero.mp hq with h | h
          · exact_mod_cast h
          · exact absurd h hwpos.ne'
        have hr00 : r = 0 := by exact_mod_cast hr0
        rw [hp0, hq0, hr00] at hAB
        simp at hAB
        linarith
      · have hw : w = 0 := (mul_eq_zero.mp hzw).resolve_left hz
        have e3 : (((s * y + u : ℚ)) : ℝ) + ((t * z - 2 * y : ℚ) : ℝ) * lam = 0 := by
          push_cast
          rw [ha, hb, hx, hw] at hAC
          push_cast at hAC
          linarith
        obtain ⟨h3, -⟩ := irr_lin hirr _ _ e3
        have h30 : (s : ℚ) * y + u = 0 := h3
        have hs0 : (s : ℚ) * y = 0 := by
          have := mul_nonneg (Nat.cast_nonneg (α := ℚ) s) hypos.le
          have := Nat.cast_nonneg (α := ℚ) u
          linarith
        have hu0 : (u : ℚ) = 0 := by
          have := mul_nonneg (Nat.cast_nonneg (α := ℚ) s) hypos.le
          have := Nat.cast_nonneg (α := ℚ) u
          linarith
        have hs : s = 0 := by
          rcases mul_eq_zero.mp hs0 with h | h
          · exact_mod_cast h
          · exact absurd h hypos.ne'
        have hu : u = 0 := by exact_mod_cast hu0
        rcases hFA with h | h
        · exact h hs
        · exact h hu
    · refine ⟨hy, ?_⟩
      by_cases hz : z = 0
      · exfalso
        have hwpos : 0 < w := hq_ha hb0 hb hz
        have h1'' : (q : ℚ) * w + r = 0 := by rw [hy] at h1; linarith
        have hq0 : (q : ℚ) * w = 0 := by
          have := mul_nonneg (Nat.cast_nonneg (α := ℚ) q) hwpos.le
          have := Nat.cast_nonneg (α := ℚ) r
          linarith
        have hr0 : (r : ℚ) = 0 := by
          have := mul_nonneg (Nat.cast_nonneg (α := ℚ) q) hwpos.le
          have := Nat.cast_nonneg (α := ℚ) r
          linarith
        have hq : q = 0 := by
          rcases mul_eq_zero.mp hq0 with h | h
          · exact_mod_cast h
          · exact absurd h hwpos.ne'
        have hr : r = 0 := by exact_mod_cast hr0
        rcases hFB with h | h
        · exact h hq
        · exact h hr
      · exact (mul_eq_zero.mp hzw).resolve_left hz
  obtain ⟨hy0, hw0⟩ := hyw
  have hxpos : 0 < x := by
    have : (0 : ℝ) < x * lam := by rw [ha, hy0] at ha0; simpa using ha0
    have := pos_of_mul_pos_left this hlam0.le
    exact_mod_cast this
  have hzpos : 0 < z := by
    have : (0 : ℝ) < z * lam := by rw [hb, hw0] at hb0; simpa using hb0
    have := pos_of_mul_pos_left this hlam0.le
    exact_mod_cast this
  have hr : r = 0 := by
    rw [hy0, hw0] at h1
    have : (r : ℚ) = 0 := by simpa using h1
    exact_mod_cast this
  have e4 : (((u : ℚ) - x * N : ℚ) : ℝ) + ((s * x + t * z : ℚ) : ℝ) * lam = 0 := by
    push_cast
    rw [ha, hb, hy0, hw0] at hAC
    push_cast at hAC
    have : (2 * (x * lam)) * lam = x * N := by
      have : (2 * (x * lam)) * lam = x * (2 * lam ^ 2) := by ring
      rw [this, hlam]
    nlinarith [this]
  obtain ⟨-, h4⟩ := irr_lin hirr _ _ e4
  have hst : (s : ℚ) * x + t * z = 0 := h4
  have hs0 : (s : ℚ) * x = 0 := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℚ) s) hxpos.le
    have := mul_nonneg (Nat.cast_nonneg (α := ℚ) t) hzpos.le
    linarith
  have ht0 : (t : ℚ) * z = 0 := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℚ) s) hxpos.le
    have := mul_nonneg (Nat.cast_nonneg (α := ℚ) t) hzpos.le
    linarith
  have hs : s = 0 := by
    rcases mul_eq_zero.mp hs0 with h | h
    · exact_mod_cast h
    · exact absurd h hxpos.ne'
  have ht : t = 0 := by
    rcases mul_eq_zero.mp ht0 with h | h
    · exact_mod_cast h
    · exact absurd h hzpos.ne'
  exact ⟨hy0, hw0, hr, hs, ht⟩

/-- Non-vacuity of `l75_case2_free`: `lam = sqrt 5` (`N = 10`), `a = 2 sqrt 5 / 5`, `b = sqrt 5 / 5`, `AB = 2a + b`, `AC = 2 a lam = 4 c`.  This is the
numerology of the classical 10-tiling of the isosceles triangle `(sqrt 5, sqrt 5, 4)` by the `(1,2,sqrt 5)/sqrt 5` right triangle; that tiling is NOT in the
corpus, so no real-dissection witness of `l75_case2_real` exists here. -/
theorem l75_case2_witness :
    ∃ (lam a b : ℝ) (N : ℕ) (x y z w : ℚ) (p q r s t u : ℕ), Irrational lam ∧ 0 < lam ∧ 2 * lam ^ 2 = N ∧
      a = x * lam + y ∧ b = z * lam + w ∧ 0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 = 1 ∧ x * y = 0 ∧
      lam = p * a + q * b + r ∧ 2 * a * lam = s * a + t * b + u ∧ (q ≠ 0 ∨ r ≠ 0) ∧ (s ≠ 0 ∨ u ≠ 0) := by
  have s5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hirr : Irrational (Real.sqrt 5) := irrational_sqrt_natCast_iff.mpr (by
    rintro ⟨r, hr⟩
    have : r ≤ 3 := by nlinarith
    interval_cases r <;> norm_num at hr)
  have hs : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  refine ⟨Real.sqrt 5, 2 / 5 * Real.sqrt 5, 1 / 5 * Real.sqrt 5, 10, 2 / 5, 0, 1 / 5, 0, 2, 1, 0, 0, 0, 4,
    hirr, by linarith, by push_cast; nlinarith, by push_cast; ring, by push_cast; ring, by nlinarith, by nlinarith,
    by nlinarith, by norm_num, by push_cast; ring, by push_cast; nlinarith, Or.inl (by norm_num), Or.inr (by norm_num)⟩

end Erdos634.BeesonFan4

#print axioms Erdos634.BeesonFan4.l75_case2_free
#print axioms Erdos634.BeesonFan4.l75_case2_witness
