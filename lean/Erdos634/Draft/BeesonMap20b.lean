import Erdos634.Draft.LaczFormalT6
import Erdos634.Draft.LaczFormalSWWExist

/-!
# Beeson map, batch 20b: I-T2.1, the 30-60-90 branch (Snover-Waiveris-Williams; Beeson-Rosu Thm 5)

NOTE, UNAUDITED.  Credit: Snover, Waiveris, Williams (Discrete Math 91 (1991)), Michael Beeson (arXiv 1206.1974 v7, Thm 2.1),
Beeson-Rosu, Roșu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

Printed: a triangle tiled by `N` similar triangles with `N` not a square is a right triangle with `N = M^2 + K^2`, or the
30-60-90 triangle with `N = 3 k^2`.  The general statement is `LaczFormalT6.reptile_SWW`.  Here the 30-60-90 branch is stated
separately: if the tile is 30-60-90 (angles `pi/6, pi/3, pi/2`) and the target is similar to it, then `N` is a square or
`N = 3 m^2`; the sum-of-two-squares alternative is excluded (the legs ratio `1 : sqrt 3` is irrational).  Witness: `N = 3`
(`sww_three_exists 1`), non-vacuous; and the converse for every `m >= 1` (`sww_three_exists`).
-/

namespace Erdos634.BeesonMap20b

open Erdos634.Geometry Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal

private theorem rightlegs_not_306090 {N : ℕ} (D : CongruentDissection N) (A B : ℕ) (hN : N = A ^ 2 + B ^ 2)
    (hsq : ¬ IsSquare N) (hR : RightLegs D A B) (hT : TileAngles D (Real.pi / 6) (Real.pi / 3) (Real.pi / 2)) :
    False := by
  obtain ⟨i, j, k, hij, hik, hjk, hk, hl⟩ := hR
  obtain ⟨σ, h0, h1, h2⟩ := hT
  have hpi := Real.pi_pos
  have hall : ∀ x : Fin 3, D.model.angleAt x = Real.pi / 6 ∨ D.model.angleAt x = Real.pi / 3 ∨
      D.model.angleAt x = Real.pi / 2 := by
    intro x
    obtain ⟨a, rfl⟩ := σ.surjective x
    fin_cases a
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
  have hsum : D.model.angleAt i + D.model.angleAt j + D.model.angleAt k = Real.pi := by
    have hs := angleAt_sum D.model
    fin_cases i <;> fin_cases j <;> fin_cases k <;> (try simp at hij hik hjk) <;> (try simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]) <;> linarith
  have pi' := D.model.angleAt_pos' i
  have pj' := D.model.angleAt_pos' j
  have key : (D.model.angleAt i = Real.pi / 6 ∧ D.model.angleAt j = Real.pi / 3) ∨
      (D.model.angleAt i = Real.pi / 3 ∧ D.model.angleAt j = Real.pi / 6) := by
    rcases hall i with h | h | h <;> rcases hall j with h' | h' | h' <;>
      first | (left; exact ⟨h, h'⟩) | (right; exact ⟨h, h'⟩) | (exfalso; linarith)
  have hls := Tri.lawSin D.model i j
  have hoi := D.model.oppLen_pos i
  have hoj := D.model.oppLen_pos j
  have s6 : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  have s3 : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have hirr : Irrational (Real.sqrt 3) := Nat.prime_three.irrational_sqrt
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  -- ratio of the two legs is `sqrt 3` or its inverse, hence irrational; but it equals `A/B`.
  have hAB : (A = 0 ∧ B = 0) ∨ (0 < A ∧ 0 < B) := by
    rcases Nat.eq_zero_or_pos A with ha | ha <;> rcases Nat.eq_zero_or_pos B with hb | hb
    · exact Or.inl ⟨ha, hb⟩
    · exfalso; subst ha; simp only [Nat.cast_zero, mul_zero] at hl; linarith [mul_pos hoi (show (0:ℝ) < B by exact_mod_cast hb)]
    · exfalso; subst hb; simp only [Nat.cast_zero, mul_zero] at hl; linarith [mul_pos hoj (show (0:ℝ) < A by exact_mod_cast ha)]
    · exact Or.inr ⟨ha, hb⟩
  rcases hAB with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact hsq ⟨0, by rw [hN, ha, hb]; simp⟩
  · have hA : (0:ℝ) < A := by exact_mod_cast ha
    have hB : (0:ℝ) < B := by exact_mod_cast hb
    rcases key with ⟨ei, ej⟩ | ⟨ei, ej⟩
    · rw [ei, ej, s6, s3] at hls
      -- oppLen j = sqrt3 * oppLen i
      have e1 : D.model.oppLen j = Real.sqrt 3 * D.model.oppLen i := by linarith
      have e2 : (B : ℝ) = Real.sqrt 3 * A := by
        have : D.model.oppLen i * B = D.model.oppLen i * (Real.sqrt 3 * A) := by rw [hl, e1]; ring
        exact mul_left_cancel₀ hoi.ne' this
      exact hirr ⟨(B : ℚ) / A, by push_cast; field_simp; linarith⟩
    · rw [ei, ej, s6, s3] at hls
      have e1 : D.model.oppLen i = Real.sqrt 3 * D.model.oppLen j := by linarith
      have e2 : (A : ℝ) = Real.sqrt 3 * B := by
        have : D.model.oppLen j * A = D.model.oppLen j * (Real.sqrt 3 * B) := by rw [← hl, e1]; ring
        exact mul_left_cancel₀ hoj.ne' this
      exact hirr ⟨(A : ℚ) / B, by push_cast; field_simp; linarith⟩

/-- **Snover-Waiveris-Williams / Beeson-Rosu Thm 5, 30-60-90 branch (I-T2.1).**  Tile 30-60-90, target similar to the tile:
`N` is a perfect square or `N = 3 m^2`. -/
theorem sww_306090 {N : ℕ} (D : CongruentDissection N) (hs : SimilarTM D)
    (hT : TileAngles D (Real.pi / 6) (Real.pi / 3) (Real.pi / 2)) :
    IsSquare N ∨ ∃ m : ℕ, N = 3 * m ^ 2 := by
  rcases Erdos634.Draft.LaczFormal.reptile_SWW D hs with h | ⟨A, B, hN, hR⟩ | ⟨h, -⟩
  · exact Or.inl h
  · by_cases hsq : IsSquare N
    · exact Or.inl hsq
    · exact (rightlegs_not_306090 D A B hN hsq hR hT).elim
  · exact Or.inr h

/-- Non-vacuity: a `CongruentDissection 3` with similar target and 30-60-90 tile; `N = 3` is not a square, `N = 3 * 1^2`. -/
theorem sww_306090_wit : ∃ D : CongruentDissection 3, SimilarTM D ∧
    TileAngles D (Real.pi / 6) (Real.pi / 3) (Real.pi / 2) := by
  simpa using Erdos634.Draft.LaczFormal.sww_three_exists 1 one_pos

/-- Converse (existence for every `m >= 1`, restated from `sww_three_exists`). -/
theorem sww_306090_exists (m : ℕ) (hm : 0 < m) : ∃ D : CongruentDissection (3 * m ^ 2), SimilarTM D ∧
    TileAngles D (Real.pi / 6) (Real.pi / 3) (Real.pi / 2) := by
  have := Erdos634.Draft.LaczFormal.sww_three_exists m hm
  have e : m * m * 3 = 3 * m ^ 2 := by ring
  rw [e] at this
  exact this

end Erdos634.BeesonMap20b

#print axioms Erdos634.BeesonMap20b.sww_306090
#print axioms Erdos634.BeesonMap20b.sww_306090_wit
#print axioms Erdos634.BeesonMap20b.sww_306090_exists
