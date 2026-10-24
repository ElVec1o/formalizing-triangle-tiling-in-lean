import Erdos634.Draft.BeesonH1UncL28
import Erdos634.Draft.BeesonColoringThm1
import Erdos634.Draft.BeesonColoringThm13
import Erdos634.Draft.BeesonColoringThm15
import Erdos634.Draft.BeesonColoringThm21
import Erdos634.Draft.BeesonColoringCor7
import Erdos634.Draft.BeesonColoringThm1ColourWit77

/-!
# Beeson (arXiv 1206.2229v4) coloring block: Lemma 1 discharged (hypothesis `alpha not in Q pi` replaced by "target not similar")

NOTE, UNAUDITED (depends on the unaudited `lacz51_all`).  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 1, Thm 1, 13, 15,
21, Cor 7), Laczkovich (Discrete Math. 140 (1995) Thm 5.1, 5.3), Beeson-Zhang.  Formalization debt.

Each `*_h1unc` is the original theorem with `hα : ¬ ∃ r : ℚ, α = r π` replaced by `hns` (the target is NOT similar to the tile,
`¬ Triple3 ...`, the hypothesis of `BeesonH1.lemma1_unconditional`; Beeson's hypothesis (ii) of Lemma 12 / Thm 1).
Non-vacuity: `hns` holds at Beeson's 77-tiling (`hns_77`, using `alpha44_irr`; a similar target would force `alpha` rational
by `not_triple3_shape4`), and every `*_wit77` applies the wrapper there.
-/

open scoped Classical

namespace Erdos634.BeesonColoring2

open Erdos634.Geometry Erdos634.BeesonColoring Erdos634.BeesonH1 Erdos634.Draft.FluxGridWitness

variable {N : ℕ}

theorem thm1_h1unc (D : CongruentDissection N) {α β a b c : ℝ}
    (hrel : 3 * α + 2 * β = Real.pi) (h : D.model.ThreeAlphaData α β a b c)
    (hns : ¬ Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) α β (2 * α + β)) :
    ((D.target.angleAt 0 = α ∧ D.target.angleAt 1 = α ∧ D.target.angleAt 2 = α + 2 * β) →
      ∃ M : ℤ, 0 < M ∧ (M : ℝ) * (a + b + c) =
        D.target.oppLen 0 + D.target.oppLen 1 + D.target.oppLen 2) ∧
    ((D.target.angleAt 0 = β ∧ D.target.angleAt 1 = β ∧ D.target.angleAt 2 = 3 * α) →
      ∃ M : ℤ, 0 < M ∧ (M : ℝ) * (a + b + c) =
        D.target.oppLen 0 + D.target.oppLen 1 + D.target.oppLen 2) ∧
    ((D.target.angleAt 0 = α + β ∧ D.target.angleAt 1 = α + β ∧ D.target.angleAt 2 = α) →
      ∃ M : ℤ, 0 < M ∧ (M : ℝ) * (a + b + c) =
        D.target.oppLen 0 + D.target.oppLen 1 - D.target.oppLen 2) ∧
    ((D.target.angleAt 0 = 2 * α ∧ D.target.angleAt 1 = α ∧ D.target.angleAt 2 = 2 * β) →
      ∃ M : ℤ, 0 < M ∧ (M : ℝ) * (a + b + c) =
        D.target.oppLen 0 - D.target.oppLen 1 + D.target.oppLen 2) ∧
    ((D.target.angleAt 0 = 2 * α ∧ D.target.angleAt 1 = β ∧ D.target.angleAt 2 = α + β) →
      ∃ M : ℤ, 0 < M ∧ (M : ℝ) * (a + b + c) =
        D.target.oppLen 0 - D.target.oppLen 1 + D.target.oppLen 2) :=
  thm1 D (lemma1_unconditional D hrel h hns) hrel h

theorem thm13_h1unc (D : CongruentDissection N) {α β a b c : ℝ}
    (hrel : 3 * α + 2 * β = Real.pi) (h : D.model.ThreeAlphaData α β a b c)
    (hns : ¬ Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) α β (2 * α + β))
    (hP0 : D.target.angleAt 0 = 2 * α) (hP1 : D.target.angleAt 1 = α)
    (hP2 : D.target.angleAt 2 = 2 * β) :
    ∃ (M : ℤ) (s : ℚ), 0 < M ∧ (s : ℝ) = a / c ∧ (s : ℝ) = 2 * Real.sin (α / 2) ∧
      b = (1 - (s : ℝ) ^ 2) * c ∧ 0 < s ∧ s < 1 ∧
      (N : ℚ) * ((1 - s) ^ 2 * (2 + s) ^ 2) = (M : ℚ) ^ 2 * ((2 - s ^ 2) * (3 - s ^ 2)) ∧
      (N : ℚ) / (M : ℚ) ^ 2 = (2 - s ^ 2) * (3 - s ^ 2) / ((1 - s) ^ 2 * (2 + s) ^ 2) :=
  thm13 D (lemma1_unconditional D hrel h hns) hrel h hP0 hP1 hP2

theorem thm15_only_if_h1unc (D : CongruentDissection N) {α β k : ℝ} (a b c : ℤ) (hk : 0 < k)
    (hrel : 3 * α + 2 * β = Real.pi)
    (h : D.model.ThreeAlphaData α β (k * a) (k * b) (k * c))
    (hns : ¬ Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) α β (2 * α + β))
    (hP0 : D.target.angleAt 0 = 2 * α) (hP1 : D.target.angleAt 1 = α)
    (hP2 : D.target.angleAt 2 = 2 * β) :
    0 < c ∧ (2 * Real.sin (α / 2) : ℝ) = (a : ℝ) / c ∧ b * c = c ^ 2 - a ^ 2 ∧ c ∣ a ^ 2 ∧
      ∃ M : ℤ, 0 < M ∧ (N : ℤ) * (b + c - a) ^ 2 = (b + c) * (b + 2 * c) * M ^ 2 :=
  thm15_only_if D a b c hk (lemma1_unconditional D hrel h hns) hrel h hP0 hP1 hP2

theorem thm21_h1unc (D : CongruentDissection N) {α β a b c : ℝ}
    (hrel : 3 * α + 2 * β = Real.pi) (h : D.model.ThreeAlphaData α β a b c)
    (hns : ¬ Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) α β (2 * α + β))
    (hP0 : D.target.angleAt 0 = α + β) (hP1 : D.target.angleAt 1 = α + β)
    (hP2 : D.target.angleAt 2 = α) :
    ∃ (M : ℤ) (s : ℚ), 0 < M ∧ (s : ℝ) = a / c ∧ (s : ℝ) = 2 * Real.sin (α / 2) ∧
      0 < s ∧ s < 1 ∧ b = (1 - (s : ℝ) ^ 2) * c ∧
      (N : ℚ) * (1 - s) = (M : ℚ) ^ 2 * (1 + s) ∧
      (N : ℚ) / (M : ℚ) ^ 2 = (1 + s) / (1 - s) ∧
      s = ((N : ℚ) - (M : ℚ) ^ 2) / ((N : ℚ) + (M : ℚ) ^ 2) ∧
      D.target.oppLen 0 = (M : ℝ) * (1 + (s : ℝ)) * c ∧
      D.target.oppLen 1 = (M : ℝ) * (1 + (s : ℝ)) * c ∧
      D.target.oppLen 2 = (M : ℝ) * (1 + (s : ℝ)) * a ∧
      ((M : ℝ) * (1 + (s : ℝ))) ^ 2 * c = N * b ∧
      (M : ℚ) ^ 2 = N * ((1 - s) / (1 + s)) ∧
      (s : ℝ) = D.target.oppLen 2 / D.target.oppLen 0 :=
  thm21 D (lemma1_unconditional D hrel h hns) hrel h hP0 hP1 hP2

theorem cor7_only_if_h1unc (D : CongruentDissection N) {α β A B C : ℝ}
    (hrel : 3 * α + 2 * β = Real.pi) (h : D.model.ThreeAlphaData α β A B C)
    (hns : ¬ Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) α β (2 * α + β))
    (hP0 : D.target.angleAt 0 = 2 * α) (hP1 : D.target.angleAt 1 = α) (hP2 : D.target.angleAt 2 = 2 * β) :
    ∃ q : ℚ, 2 * Real.sin (α / 2) = (q : ℝ) :=
  Erdos634.BeesonColoring.Cor7.cor7_only_if D (lemma1_unconditional D hrel h hns) hrel h hP0 hP1 hP2

/-! ### Witness: the 77-tiling satisfies `hns` -/

/-- A target with angles `(2 alpha, alpha, 2 beta)` is never similar to the tile when `alpha` is irrational
(a similarity would force `alpha` to be `0`, `pi/7` or `pi/3`). -/
theorem not_triple3_shape4 {α β : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hrel : 3 * α + 2 * β = Real.pi) :
    ¬ Triple3 (2 * α) α (2 * β) α β (2 * α + β) := by
  intro h
  unfold Triple3 at h
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    first
    | exact hα ⟨0, by push_cast; linarith⟩
    | exact hα ⟨1/7, by push_cast; linarith [Real.pi_pos]⟩
    | exact hα ⟨1/3, by push_cast; linarith [Real.pi_pos]⟩

theorem not_triple3_shape4_wit : ¬ Triple3 (2 * α44) α44 (2 * β44) α44 β44 (2 * α44 + β44) :=
  not_triple3_shape4 α44_irr three_α_two_β

/-- all hypotheses of the `*_h1unc` theorems (shape `(2 alpha, alpha, 2 beta)`) hold at Beeson's 77-tiling, and the
conclusion of `thm13_h1unc` follows there. -/
theorem wit77 : ∃ D : CongruentDissection 77,
    D.model.ThreeAlphaData α44 β44 2 3 4 ∧ D.target.angleAt 0 = 2 * α44 ∧ D.target.angleAt 1 = α44 ∧
      D.target.angleAt 2 = 2 * β44 ∧
      (¬ Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) α44 β44 (2 * α44 + β44)) ∧
      ∃ (M : ℤ) (s : ℚ), 0 < M ∧ (s : ℝ) = 2 / 4 ∧
      ((77 : ℕ) : ℚ) * ((1 - s) ^ 2 * (2 + s) ^ 2) = (M : ℚ) ^ 2 * ((2 - s ^ 2) * (3 - s ^ 2)) := by
  obtain ⟨D, h, e0, e1, e2, -, -, -⟩ := W77.exists_D77'
  have hns : ¬ Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) α44 β44 (2 * α44 + β44) := by
    rw [e0, e1, e2]; exact not_triple3_shape4_wit
  obtain ⟨M, s, hM, hs, -, -, -, -, heq, -⟩ := thm13_h1unc D three_α_two_β h hns e0 e1 e2
  refine ⟨D, h, e0, e1, e2, hns, M, s, hM, ?_, heq⟩
  rw [hs]

end Erdos634.BeesonColoring2

#print axioms Erdos634.BeesonColoring2.thm1_h1unc
#print axioms Erdos634.BeesonColoring2.thm13_h1unc
#print axioms Erdos634.BeesonColoring2.thm15_only_if_h1unc
#print axioms Erdos634.BeesonColoring2.thm21_h1unc
#print axioms Erdos634.BeesonColoring2.cor7_only_if_h1unc
#print axioms Erdos634.BeesonColoring2.wit77
