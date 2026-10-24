import Erdos634.Draft.TheoremPConditional
import Erdos634.Draft.Rows11_13AnyLabel
import Erdos634.Draft.FluxFRow14AnyLabel
import Erdos634.Draft.FluxFRow15AnyLabel

/-!
# Beeson map, batch 22c: T-T9 (non-similar tilings with `3 alpha + 2 beta = pi`: the tile is rational), all five shapes

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Theorem 9 and Lemma 11; arXiv 2607.23453 v2, Theorem 9 via
Laczkovich), Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

Printed Theorem 9: triangle `ABC`, not similar to `T`, tiled by copies of `T` with `3 alpha + 2 beta = pi` (alpha not a rational
multiple of `pi`): `T` is rational.  Printed proof: Lemma 11 puts `ABC` in one of five shapes
`(beta,3alpha,beta)`, `(alpha+beta, alpha, alpha+beta)`, `(alpha, alpha+2beta, alpha)` [isosceles shapes], `(2alpha,alpha,2beta)`,
`(2alpha,beta,alpha+beta)`; then Theorems 5, 6, 8 give rationality.  In the Lean corpus the five shapes are
`TheoremPConditional.ThreeTwoCase` (the output of Lemma C / Corollary C', `LemmaCFinal.lemmaC_general`), and the five
rationality theorems are the pre-existing `Row11`..`Row15` `.rational_any_label`.  Here they are assembled into ONE statement
over all five shapes: `thm9_rational` (conclusion `a = s c`, `b = (1 - s^2) c`, `s` rational: the sides are rational
multiples of `c`).  Previous coverage in the map was "three of five shapes"; this closes the other two (Row11, Row13) by
the same dispatch as `Chain15.chain_conditional`.

NOT included: the derivation of the five shapes from `3 alpha + 2 beta = pi` + non-similarity alone (Lemma 11; in the corpus it
is the `ThreeTwoCase` branch of `lemmaC_general`, which also covers the other tile types).
-/

open Erdos634.Geometry Erdos634.Draft.TheoremPConditional

namespace Erdos634.BeesonMap22c

/-- **Theorem 9 (Beeson), all five shapes.** -/
theorem thm9_rational {N : ℕ} (D : CongruentDissection N) (h : ThreeTwoCase D) :
    ∃ α β a b c : ℝ, IrrPi α ∧ 3 * α + 2 * β = Real.pi ∧ D.model.ThreeAlphaData α β a b c ∧
      ∃ s : ℚ, a = (s : ℝ) * c ∧ b = (1 - (s : ℝ) ^ 2) * c := by
  obtain ⟨α, β, a, b, c, hα, hrel, hd, hsh⟩ := h
  refine ⟨α, β, a, b, c, hα, hrel, hd, ?_⟩
  obtain ⟨σ, m0, o0, m1, o1, m2, o2⟩ := id hd
  have s01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have s20 : σ 2 ≠ σ 0 := σ.injective.ne (by decide)
  have s21 : σ 2 ≠ σ 1 := σ.injective.ne (by decide)
  rcases hsh with ⟨τ, t0, t1, t2⟩ | ⟨τ, t0, t1, t2⟩ | ⟨τ, t0, t1, t2⟩ | ⟨τ, t0, t1, t2⟩ | ⟨τ, t0, t1, t2⟩
  · obtain ⟨r, hr, hb⟩ := Row12.rational_any_label D hα hrel hd (τ.injective.ne (by decide : (0 : Fin 3) ≠ 1)) t0 t1
    exact ⟨r, hr, hb⟩
  · obtain ⟨r, hr, hb⟩ := Row13.rational_any_label D hα hrel hd (τ.injective.ne (by decide : (0 : Fin 3) ≠ 1)) t0 t1
    exact ⟨r, hr, hb⟩
  · obtain ⟨r, hr⟩ := Row14.rational_any_label D α β hα hrel s01 s20 s21 m0 m1
      (τ.injective.ne (by decide : (0 : Fin 3) ≠ 1)) t0 t1
    rw [o0, o2] at hr
    exact ⟨r, hr, Rows11_13AnyLabel.b_of_rational hrel hd hr⟩
  · obtain ⟨r, hr, -⟩ := Row15.rational_any_label D α β hα hrel s01 s20 s21 m0 m1
      (τ.injective.ne (by decide : (0 : Fin 3) ≠ 1)) t0 t1
    rw [o0, o2] at hr
    exact ⟨r, hr, Rows11_13AnyLabel.b_of_rational hrel hd hr⟩
  · obtain ⟨r, hr, hb⟩ := Row11.rational_any_label D hα hrel hd (τ.injective.ne (by decide : (0 : Fin 3) ≠ 1)) t0 t1
    exact ⟨r, hr, hb⟩

/-- Non-vacuity on the certified 44-tiling (shape `(beta,3alpha,beta)`): the hypothesis `ThreeTwoCase` holds on a real dissection
and the theorem fires. -/
theorem thm9_rational_44 :
    ∃ α β a b c : ℝ, IrrPi α ∧ 3 * α + 2 * β = Real.pi ∧ D44.model.ThreeAlphaData α β a b c ∧
      ∃ s : ℚ, a = (s : ℝ) * c ∧ b = (1 - (s : ℝ) ^ 2) * c :=
  thm9_rational D44 lemmaC_conclusion_real_44.1

end Erdos634.BeesonMap22c

#print axioms Erdos634.BeesonMap22c.thm9_rational
