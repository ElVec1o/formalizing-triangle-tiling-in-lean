import Mathlib
import Erdos634.Draft.Wk28Thm31If
import Erdos634.Draft.LaczFormalRG9Geo
import Erdos634.Draft.LaczFormalRG4AngleSum
import Erdos634.Draft.LaczFormalVW1

/-!
# Wk69G: the case `delta = pi/2` of Theorem 3.1 (iii) is the parallelogram case (item 15c, atom R9b)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, Theorem 3.1 (iii) and (ii)).

PRINTED.  Theorem 3.1 (iii): rational, `N - 2` angles `delta` with `cos delta` rational, the two others integer multiples of `pi - delta`.  For `delta = pi/2` the two other angles are `m pi/2`, `n pi/2`;
a strictly convex polygon has all angles in `(0, pi)`, so `m = n = 1` and all `M` angles are right angles; the angle sum `M pi/2 = (M - 2) pi` gives `M = 4`, a convex quadrilateral with all angles `pi/2`,
hence a parallelogram (clause (ii) of the same theorem; `quad_parallelogram_gen` with `theta = pi/2`).
`cond3_halfpi_isPara`: `Cond3` data with `delta = pi/2` gives `IsPara P` (and then `thm31_if_i_ii` gives the infinite spectrum, `halfpi_spec_infinite`).
-/

namespace Erdos634.Draft.Wk69

open scoped Classical
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal.RG Erdos634.Laczkovich9z6

theorem cond3_halfpi_isPara {M : ℕ} [NeZero M] (P : ConvPoly M) (i j : Fin M) (hij : i ≠ j)
    (hang : ∀ k, k ≠ i → k ≠ j → P.angle k = Real.pi / 2) (m n : ℕ)
    (hi : P.angle i = m * (Real.pi - Real.pi / 2)) (hj : P.angle j = n * (Real.pi - Real.pi / 2)) : IsPara P := by
  have hpi := Real.pi_pos
  have hmn : ∀ (k : Fin M) (m : ℕ), P.angle k = m * (Real.pi - Real.pi / 2) → P.angle k = Real.pi / 2 := by
    intro k m hk
    obtain ⟨b0, b1⟩ := polyAngle_bounds P k
    rw [hk] at b0 b1
    have e : (m : ℝ) * (Real.pi - Real.pi / 2) = (m : ℝ) * (Real.pi / 2) := by ring
    rw [e] at b0 b1
    have h1 : (0 : ℝ) < m := by
      by_contra hc; push Not at hc; nlinarith
    have h2 : (m : ℝ) < 2 := by nlinarith
    have : m = 1 := by
      have : (0 : ℕ) < m := by exact_mod_cast h1
      have : m < 2 := by exact_mod_cast h2
      omega
    rw [hk, this]; simp; ring
  have hall : ∀ k, P.angle k = Real.pi / 2 := by
    intro k
    by_cases hki : k = i
    · subst hki; exact hmn k m hi
    · by_cases hkj : k = j
      · subst hkj; exact hmn k n hj
      · exact hang k hki hkj
  have hsum := poly_angle_sum P
  simp only [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have h3 := P.three_le
  have hM : M = 4 := by
    have e : (((M - 2 : ℕ)) : ℝ) = (M : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [e] at hsum
    have : (M : ℝ) = 4 := by nlinarith
    exact_mod_cast this
  subst hM
  refine ⟨rfl, fun a => ?_⟩
  exact quad_parallelogram_gen P a (Real.pi / 2) (hall _) (by rw [hall]; ring) (hall _)

/-- the `delta = pi/2` case of `Cond3 -> (Spec P).Infinite`: all angles are right angles, `P` is a parallelogram, and the parallelogram clause applies -/
theorem halfpi_spec_infinite {M : ℕ} [NeZero M] (P : ConvPoly M) (i j : Fin M) (hij : i ≠ j)
    (hang : ∀ k, k ≠ i → k ≠ j → P.angle k = Real.pi / 2) (m n : ℕ)
    (hi : P.angle i = m * (Real.pi - Real.pi / 2)) (hj : P.angle j = n * (Real.pi - Real.pi / 2)) : (Spec P).Infinite :=
  Erdos634.Draft.Wk28Thm31If.thm31_if_i_ii P (Or.inr (cond3_halfpi_isPara P i j hij hang m n hi hj))

/-- witness: the unit square satisfies the hypotheses (`i = 0`, `j = 1`, `m = n = 1`) -/
theorem halfpi_witness : ∃ (P : ConvPoly 4) (i j : Fin 4), i ≠ j ∧ (∀ k, k ≠ i → k ≠ j → P.angle k = Real.pi / 2) ∧
    P.angle i = (1 : ℕ) * (Real.pi - Real.pi / 2) ∧ P.angle j = (1 : ℕ) * (Real.pi - Real.pi / 2) := by
  have hsq : ∀ k : Fin 4, (Erdos634.Draft.LaczFormal.RG.rectPoly 1 1 one_pos one_pos).angle k = Real.pi / 2 :=
    fun k => Erdos634.Laczkovich.VW1.rect_angle 1 1 one_pos one_pos k
  exact ⟨_, 0, 1, by decide, fun k _ _ => hsq k, by rw [hsq]; ring, by rw [hsq]; ring⟩

#print axioms Erdos634.Draft.Wk69.cond3_halfpi_isPara

end Erdos634.Draft.Wk69
