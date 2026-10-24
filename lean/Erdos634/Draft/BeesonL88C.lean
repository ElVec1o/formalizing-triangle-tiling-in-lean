import Mathlib
import Erdos634.Draft.BeesonL88B
import Erdos634.Draft.BeesonL86E

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i) / BM-L75: a real witness (p, r) = (1, 2), N = 10 -- chunk C: the hypothesis package holds

NOTE, UNAUDITED.  2026-10-24.  Credit: Michael Beeson (1206.1974 v7 Lemma 7.5, Theorem 7.8, Theorem 7.10), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`witness_instance`: the real tiling of `ISO sqrt5 (2 sqrt5)` by 10 right triangles with legs `1, 2` (`BeesonT710.thm710_ii_if 1 2`), put in normal form by `BeesonMap36.normal_form`,
satisfies EVERY hypothesis of `BeesonL79.Lemma75iInputs'''` (`lam = sqrt 5` irrational, `2 lam^2 = 10 = N`, `a^2 + b^2 = c^2`, `c = sideLen D 2 = 1`, isosceles target, base angle = model angle at 0,
right angle at model vertex 1, `IrrPi (model angle 2)`), and also the inputs of `boundary_analogue` (`kR = 1`, `hH : L71Hyp`, `alpha <> beta`, `c = dist (model 2) (model 0)`, `NoRelation D`).
Conclusions obtained: `BoundaryAnalogue D (sideLen D 2)` and `exists x z : Q, a = x lam, b = z lam` (instance of `lemma75iStmt_proved`).  So the package is satisfiable and the theorem is not vacuous.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.BeesonFan4 Erdos634.EdgeWordConversion Erdos634.Draft.BeesonFan9 Erdos634.SideWall
  Erdos634.Draft.TheoremPConditional Erdos634.Draft.BeesonL73 Erdos634.Draft.BeesonL78 Erdos634.BeesonMap36 Erdos634.Draft.LaczFormal Erdos634.BeesonMap24c
  Erdos634.Draft.BeesonL79 Erdos634.Draft.BeesonL85 Erdos634.BeesonL71 Erdos634.Draft.BeesonL86 Erdos634.Draft.BeesonL77

namespace Erdos634.Draft.BeesonL88

theorem witness_instance :
    ∃ (D : CongruentDissection N10) (lam : ℝ), Irrational lam ∧ 0 < lam ∧ 2 * lam ^ 2 = (N10 : ℝ) ∧
      sideLen D 0 ^ 2 + sideLen D 1 ^ 2 = sideLen D 2 ^ 2 ∧ sideLen D 2 = 1 ∧
      dist (D.target.pts 0) (D.target.pts 1) = dist (D.target.pts 1) (D.target.pts 2) ∧
      D.target.angleAt 0 = D.model.angleAt 0 ∧ D.model.angleAt 1 = Real.pi / 2 ∧ IrrPi (D.model.angleAt 2) ∧
      mA D 1 = Real.pi / 2 ∧ mA D (1 + 1) ≠ mA D (1 + 2) ∧ L71Hyp (mA D (1 + 1)) (mA D (1 + 2)) ∧
      sideLen D 2 = dist (D.model.pts (1 + 1)) (D.model.pts (1 + 2)) ∧ NoRelation D ∧
      BoundaryAnalogue D (sideLen D 2) ∧ ∃ x z : ℚ, sideLen D 0 = x * lam ∧ sideLen D 1 = z * lam := by
  obtain ⟨D0, α, β, ht, hg, hirr⟩ := witness_angles
  obtain ⟨D, hpy, hc1, hiso, hang, m0, m1, m2, t0, t2, t1⟩ := normal_form D0 ht hg
  have hα : IrrPi (D.model.angleAt 2) := by rw [m2]; exact hirr
  have hlam : 2 * Real.sqrt 5 ^ 2 = (N10 : ℝ) := by rw [s5_sq]; norm_num [N10]
  have hlirr : Irrational (Real.sqrt 5) := by
    have := Nat.Prime.irrational_sqrt (p := 5) (by norm_num)
    simpa using this
  have hl0 := s5_pos
  have hr : mA D 1 = Real.pi / 2 := m1
  have hs := mA_sum D
  have hγ : mA D 1 = mA D 0 + mA D 2 := by linarith
  have hαβ0 := hirr_of_irrPi D hα hγ hr
  have hno := noRelation_of_inputs D hlirr hl0 hlam hpy hc1 hiso hang m1 hα
  have hαβ : mA D (1 + 1) ≠ mA D (1 + 2) := fun h => hαβ0 ⟨1, by
    have : mA D 2 = mA D 0 := h
    rw [this]; simp⟩
  have hH : L71Hyp (mA D (1 + 1)) (mA D (1 + 2)) := Or.inl hα
  refine ⟨D, Real.sqrt 5, hlirr, hl0, hlam, hpy, hc1, hiso, hang, m1, hα, hr, hαβ, hH, rfl, hno,
    lemma75iInputs'''_proved D hlirr hl0 hlam hpy hc1 hiso hang m1 hα,
    lemma75iStmt_proved D hlirr hl0 hlam hpy hc1 hiso hang m1 hα⟩

#print axioms witness_instance

end Erdos634.Draft.BeesonL88
