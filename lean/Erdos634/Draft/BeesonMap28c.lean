import Mathlib
import Erdos634.Draft.BeesonMap28a
import Erdos634.Draft.BeesonMap22a

/-!
# Beeson map, batch 28c: a REAL witness for the hypotheses of R-L24 (`BeesonMap22a.lemma24_real`)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229v4, Lemma 24), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`BeesonMap22a.lemma24_real` (printed Lemma 24: no tile has its `gamma` corner at a vertex of the target) takes a real `CongruentDissection` whose model
has angle `0 = alpha`, `1 = beta`, `3 alpha + 2 beta = pi`, `alpha` irrational, and a target not similar to the tile; v28 recorded that no
`CongruentDissection` witness of these hypotheses was built.  The 28-tiling `BeesonMap28a.t10_witness` (tile `(2,3,4)`, target `(12,14,16)`, angles
`(2 alpha, beta, alpha + beta)` against `(alpha, beta, 2 alpha + beta)`) is one, after relabelling the model by its `ThreeAlphaData` permutation
(`CongruentDissection.relabelModel`).
-/

open scoped Classical

namespace Erdos634.Draft.BeesonMap28c

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.BeesonColoring

theorem lemma24_witness : ∃ D : CongruentDissection 28, 3 * mA D 0 + 2 * mA D 1 = Real.pi ∧
    (¬ ∃ r : ℚ, mA D 0 = (r : ℝ) * Real.pi) ∧ (¬ ∃ σ : Equiv.Perm (Fin 3), ∀ m, tA D m = mA D (σ m)) := by
  obtain ⟨D, α, β, a, b, c, hrel, hd, hP0, hP1, hP2, hns, -, -, -⟩ := Erdos634.Draft.BeesonMap28a.t10_witness
  have hns' : ¬ Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) α β (2 * α + β) := by
    rw [hP0, hP1, hP2]; exact hns
  have hα := Erdos634.BeesonH1.lemma1_unconditional D hrel hd hns'
  obtain ⟨σ, h0, -, h1, -, h2, -⟩ := hd
  have hmA : ∀ j, mA (D.relabelModel σ) j = D.model.angleAt (σ j) := fun j =>
    Erdos634.BADL2.relabel_ang D.model σ j
  have hAp : 0 < α := h0 ▸ D.model.angleAt_pos' (σ 0)
  have hBp : 0 < β := h1 ▸ D.model.angleAt_pos' (σ 1)
  have m0 : mA (D.relabelModel σ) 0 = α := by rw [hmA, h0]
  have m1 : mA (D.relabelModel σ) 1 = β := by rw [hmA, h1]
  have m2 : mA (D.relabelModel σ) 2 = 2 * α + β := by rw [hmA, h2]
  have t0 : tA (D.relabelModel σ) 0 = 2 * α := hP0
  have t1 : tA (D.relabelModel σ) 1 = β := hP1
  have t2 : tA (D.relabelModel σ) 2 = α + β := hP2
  refine ⟨D.relabelModel σ, by rw [m0, m1]; exact hrel, by rw [m0]; exact hα, ?_⟩
  rintro ⟨τ, h⟩
  have e : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have g0 := h 0
  have g1 := h 1
  have g2 := h 2
  rcases e (τ 0) with a0 | a0 | a0 <;> rcases e (τ 1) with b0 | b0 | b0 <;> rcases e (τ 2) with c0 | c0 | c0 <;>
    simp only [a0, b0, c0, m0, m1, m2, t0, t1, t2] at g0 g1 g2 <;>
    first
      | linarith
      | exact absurd (τ.injective (a0.trans b0.symm)) (by decide)
      | exact absurd (τ.injective (a0.trans c0.symm)) (by decide)
      | exact absurd (τ.injective (b0.trans c0.symm)) (by decide)

/-- **Printed Lemma 24 applied to the 28-tiling**: no tile has its `gamma` corner at a vertex of the target. -/
theorem lemma24_applied : ∃ D : CongruentDissection 28, ∀ (k : Fin 3) (i : Fin 28) (j : Fin 3),
    (D.tile i).pts j = D.target.pts k →
      cornerAngle ((D.tile i).pts (j + 1)) ((D.tile i).pts j) ((D.tile i).pts (j + 2)) ≠ mA D 2 := by
  obtain ⟨D, h3, H1, hns⟩ := lemma24_witness
  exact ⟨D, fun k i j hv hγ => lemma24_real D h3 H1 hns k i j hv hγ⟩

end Erdos634.Draft.BeesonMap28c

#print axioms Erdos634.Draft.BeesonMap28c.lemma24_witness
#print axioms Erdos634.Draft.BeesonMap28c.lemma24_applied
