import Mathlib
import Erdos634.Draft.LaczFormal2B6A

/-!
# Laczkovich, DCG 48 (2012), Lemma 3.8, irregular right-triangle case, part B: `s/m = 4/5` and `3/5`

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 3.8, p.341-342), Beeson-Zhang.
`quad_core`: `SinInd c s` for `c = (kappa + sqrt 5)/4`, `s^2 = (5 - kappa sqrt 5)/8` (`kappa = +-1`): `s^2` is not a square in `Q(sqrt 5)`
(the norm of `s^2` is `5/16`, not a rational square).  `lem38_case45` (`alpha = 2 pi/5`), `lem38_case35` (`alpha = 3 pi/10`, roles exchanged).
-/

open scoped Classical

namespace Erdos634.Laczkovich.L2B6B

open Erdos634.Laczkovich.Combi2 Erdos634.Laczkovich.L2B6A

theorem no_sq5 (w : ℚ) : w ^ 2 ≠ 5 := by
  intro hw
  have hirr : Irrational (Real.sqrt 5) := by
    have := (Nat.Prime.irrational_sqrt (p := 5) (by norm_num)); simpa using this
  apply hirr
  refine ⟨|w|, ?_⟩
  have h : ((|w| : ℚ) : ℝ) ^ 2 = 5 := by
    push_cast; rw [sq_abs]; exact_mod_cast hw
  rw [← h, Real.sqrt_sq (by positivity)]

/-- the rational norm contradiction. -/
theorem quad_contra (κ : ℚ) (hκ : κ = 1 ∨ κ = -1) (α α' β β' : ℚ)
    (E1 : 8 * (α ^ 2 + 5 * α' ^ 2) = 5 * (β ^ 2 + 5 * β' ^ 2) - 5 * κ * (2 * β * β'))
    (E2 : 8 * (2 * α * α') = 5 * (2 * β * β') - κ * (β ^ 2 + 5 * β' ^ 2)) : β = 0 ∧ β' = 0 := by
  have hN : 16 * (α ^ 2 - 5 * α' ^ 2) ^ 2 = 5 * (β ^ 2 - 5 * β' ^ 2) ^ 2 := by
    rcases hκ with rfl | rfl
    · linear_combination (1 / 4 : ℚ) * ((8 * (α ^ 2 + 5 * α' ^ 2) + (5 * (β ^ 2 + 5 * β' ^ 2) - 5 * 1 * (2 * β * β'))) * E1
        - 5 * ((8 * (2 * α * α')) + (5 * (2 * β * β') - 1 * (β ^ 2 + 5 * β' ^ 2))) * E2)
    · linear_combination (1 / 4 : ℚ) * ((8 * (α ^ 2 + 5 * α' ^ 2) + (5 * (β ^ 2 + 5 * β' ^ 2) - 5 * (-1) * (2 * β * β'))) * E1
        - 5 * ((8 * (2 * α * α')) + (5 * (2 * β * β') - (-1) * (β ^ 2 + 5 * β' ^ 2))) * E2)
  by_cases hb : β ^ 2 - 5 * β' ^ 2 = 0
  · by_cases hb' : β' = 0
    · subst hb'
      have : β ^ 2 = 0 := by linarith
      exact ⟨by simpa using this, rfl⟩
    · exfalso
      apply no_sq5 (β / β')
      field_simp
      linarith
  · exfalso
    apply no_sq5 (4 * (α ^ 2 - 5 * α' ^ 2) / (β ^ 2 - 5 * β' ^ 2))
    field_simp
    linarith

theorem quad_core (κ : ℚ) (hκ : κ = 1 ∨ κ = -1) {c s : ℝ} (hc : c = ((κ : ℝ) + Real.sqrt 5) / 4)
    (hs2 : s ^ 2 = (5 - (κ : ℝ) * Real.sqrt 5) / 8) : SinInd c s := by
  have hr : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hirr : Irrational (Real.sqrt 5) := by
    have := (Nat.Prime.irrational_sqrt (p := 5) (by norm_num)); simpa using this
  have hk2 : (κ : ℝ) * κ = 1 := by
    rcases hκ with rfl | rfl <;> norm_num
  intro a0 a1 a2 b0 b1 b2 h
  set r := Real.sqrt 5 with hrdef
  have eA : (a0 : ℝ) + a1 * c + a2 * c ^ 2 =
      ((a0 + a1 * κ / 4 + 3 * a2 / 8 : ℚ) : ℝ) + ((a1 / 4 + a2 * κ / 8 : ℚ) : ℝ) * r := by
    rw [hc]; push_cast
    linear_combination ((a2 : ℝ) / 16) * hk2 + ((a2 : ℝ) / 16) * hr
  have eB : (b0 : ℝ) + b1 * c + b2 * c ^ 2 =
      ((b0 + b1 * κ / 4 + 3 * b2 / 8 : ℚ) : ℝ) + ((b1 / 4 + b2 * κ / 8 : ℚ) : ℝ) * r := by
    rw [hc]; push_cast
    linear_combination ((b2 : ℝ) / 16) * hk2 + ((b2 : ℝ) / 16) * hr
  set α : ℚ := a0 + a1 * κ / 4 + 3 * a2 / 8 with hα
  set α' : ℚ := a1 / 4 + a2 * κ / 8 with hα'
  set β : ℚ := b0 + b1 * κ / 4 + 3 * b2 / 8 with hβ
  set β' : ℚ := b1 / 4 + b2 * κ / 8 with hβ'
  rw [eA, eB] at h ⊢
  by_cases hB0 : β = 0 ∧ β' = 0
  · obtain ⟨h1, h2⟩ := hB0
    rw [h1, h2] at h ⊢
    simp at h ⊢
    exact h
  · exfalso
    apply hB0
    have h1 : ((α : ℝ) + α' * r) = -(((β : ℝ) + β' * r) * s) := by linarith
    have h2 : 8 * ((α : ℝ) + α' * r) ^ 2 = ((β : ℝ) + β' * r) ^ 2 * (5 - κ * r) := by
      rw [h1]
      calc 8 * (-(((β : ℝ) + β' * r) * s)) ^ 2 = 8 * ((β : ℝ) + β' * r) ^ 2 * s ^ 2 := by ring
        _ = ((β : ℝ) + β' * r) ^ 2 * (5 - κ * r) := by rw [hs2]; ring
    have hA2 : ((α : ℝ) + α' * r) ^ 2 = ((α ^ 2 + 5 * α' ^ 2 : ℚ) : ℝ) + ((2 * α * α' : ℚ) : ℝ) * r := by
      push_cast; linear_combination ((α' : ℝ) ^ 2) * hr
    have hB2 : ((β : ℝ) + β' * r) ^ 2 = ((β ^ 2 + 5 * β' ^ 2 : ℚ) : ℝ) + ((2 * β * β' : ℚ) : ℝ) * r := by
      push_cast; linear_combination ((β' : ℝ) ^ 2) * hr
    rw [hA2, hB2] at h2
    have key := irr_lin hirr (8 * (α ^ 2 + 5 * α' ^ 2) - (5 * (β ^ 2 + 5 * β' ^ 2) - 5 * κ * (2 * β * β')))
      (8 * (2 * α * α') - (5 * (2 * β * β') - κ * (β ^ 2 + 5 * β' ^ 2))) (by
        push_cast
        push_cast at h2
        linear_combination h2 - (κ : ℝ) * ((2 * (β : ℝ) * β')) * hr)
    exact quad_contra κ hκ α α' β β' (by linarith [key.1]) (by linarith [key.2])

end Erdos634.Laczkovich.L2B6B

#print axioms Erdos634.Laczkovich.L2B6B.quad_core
