import Mathlib

/-!
# Beeson 1206.1974 v7, Lemma 7.1, chunk A: the angle arithmetic (an even number of non-right tiles at a straight angle)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.1 proof, "an even number of tiles at Q with an alpha or beta angle"),
Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

Pure real arithmetic.  Tile angles `alpha + beta = pi/2`.  If `x` tiles contribute `alpha`, `y` tiles `beta`, `r` tiles the right angle,
and these fill a straight angle (`pi`), then under the printed hypothesis of Lemma 7.1 (`alpha` not a rational multiple of `pi`, OR `alpha`
an odd multiple of `beta`) the number `x + y` of non-right tiles is even.
-/

namespace Erdos634.BeesonL71

/-- Printed hypothesis of Lemmas 7.1/7.2/Cor 7.3. -/
def L71Hyp (α β : ℝ) : Prop :=
  (¬ ∃ q : ℚ, α = (q : ℝ) * Real.pi) ∨ ∃ m : ℕ, Odd m ∧ α = m * β

theorem even_nonright (α β : ℝ) (hab : α + β = Real.pi / 2) (hH : L71Hyp α β) (x y r : ℕ)
    (h : (x : ℝ) * α + y * β + r * (Real.pi / 2) = Real.pi) : Even (x + y) := by
  have hpi := Real.pi_pos
  rcases hH with hirr | ⟨m, hm, hαm⟩
  · have hxy : x = y := by
      by_contra hne
      apply hirr
      have hne' : ((x : ℝ) - y) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
      refine ⟨((2 : ℚ) - y - r) / (2 * ((x : ℚ) - y)), ?_⟩
      have hb : β = Real.pi / 2 - α := by linarith
      rw [hb] at h
      push_cast
      field_simp
      nlinarith
    subst hxy; exact ⟨x, by ring⟩
  · obtain ⟨k, rfl⟩ := hm
    have hβ : β * (2 * (k : ℝ) + 2) = Real.pi / 2 := by
      have : α + β = (2 * k + 1) * β + β := by rw [hαm]; push_cast; ring
      nlinarith
    have hβpos : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have key : ((2 * k + 1) * x + y : ℝ) = (2 * k + 2) * (2 - r) := by
      have h2 : β * ((2 * k + 1) * x + y) = β * ((2 * k + 2) * (2 - r)) := by
        rw [hαm] at h
        push_cast at h
        nlinarith
      have hβne : β ≠ 0 := by
        intro h0; rw [h0] at hβ; simp at hβ; linarith
      exact mul_left_cancel₀ hβne h2
    have keyZ : ((2 * k + 1 : ℤ) * x + y) = (2 * k + 2) * (2 - r) := by exact_mod_cast key
    have : Even ((x : ℤ) + y) := by
      have h3 : ((x : ℤ) + y) = (2 * k + 2) * (2 - r) - 2 * k * x := by linarith
      exact ⟨(k + 1) * (2 - r) - k * x, by rw [h3]; ring⟩
    exact_mod_cast this

/-- Witness for the odd branch: `alpha = beta = pi/4` (`m = 1`), `x = 2`, `y = 0`, `r = 1` fill a straight angle, and `x + y` is even. -/
theorem witness_odd : L71Hyp (Real.pi / 4) (Real.pi / 4) ∧ Real.pi / 4 + Real.pi / 4 = Real.pi / 2 ∧
    ((2 : ℕ) : ℝ) * (Real.pi / 4) + ((0 : ℕ) : ℝ) * (Real.pi / 4) + ((1 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi := by
  refine ⟨Or.inr ⟨1, ⟨0, rfl⟩, by push_cast; ring⟩, by ring, by push_cast; ring⟩

end Erdos634.BeesonL71

#print axioms Erdos634.BeesonL71.even_nonright
