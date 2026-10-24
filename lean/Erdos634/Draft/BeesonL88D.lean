import Mathlib
import Erdos634.Draft.BeesonL88C

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (ii): "AC is composed only of c edges and there are no c edges on AB or BC" (irrational branch), PROVED

NOTE, UNAUDITED.  2026-10-24.  Credit: Michael Beeson (1206.1974 v7 Lemma 7.5, Corollary 7.3), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`lemma75ii_proved`: under exactly the hypotheses of `Lemma75iStmt` (irrational `lam`, `2 lam^2 = N`, right tile `a^2+b^2=c^2`, `c = sideLen D 2 = 1`, isosceles target with apex model-1 position,
`IrrPi (model angle 2)`), every tile edge on the base `AC` (side 2) has length `c`, and no tile edge on `AB` (side 0) or `BC` (side 1) has length `c`.
Proof: Cor 7.3 (`cor73`) from `BoundaryAnalogue` (`lemma75iInputs'''_proved`) and `CornerStep` at `A`, `C` (`cornerStep_inputs`); the alternative "AB and BC all c edges" is excluded as in
`lemma75i_cond`: then `|AB| = lam` (`l74_inputs_shape`) would be a natural number.
Scope as for `Lemma75iStmt`: `IrrPi(alpha)` replaces the printed `beta <> pi/6` (gap S-1; rational `beta` is BeesonL87A).  `witness_ii` records it on the N = 10 witness.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.BeesonFan4 Erdos634.EdgeWordConversion Erdos634.Draft.BeesonFan9 Erdos634.SideWall
  Erdos634.Draft.TheoremPConditional Erdos634.Draft.BeesonL73 Erdos634.Draft.BeesonL78 Erdos634.BeesonMap36 Erdos634.Draft.LaczFormal Erdos634.BeesonMap24c
  Erdos634.Draft.BeesonL79 Erdos634.Draft.BeesonL85 Erdos634.BeesonL71 Erdos634.Draft.BeesonL86 Erdos634.Draft.BeesonL77

namespace Erdos634.Draft.BeesonL88

/-- Printed Lemma 7.5 (ii), irrational-angle branch. -/
def Lemma75iiStmt : Prop :=
  ∀ {N : ℕ} (D : CongruentDissection N) {lam : ℝ}, Irrational lam → 0 < lam → 2 * lam ^ 2 = N →
    sideLen D 0 ^ 2 + sideLen D 1 ^ 2 = sideLen D 2 ^ 2 → sideLen D 2 = 1 →
    dist (D.target.pts 0) (D.target.pts 1) = dist (D.target.pts 1) (D.target.pts 2) →
    D.target.angleAt 0 = D.model.angleAt 0 → D.model.angleAt 1 = Real.pi / 2 →
    IrrPi (D.model.angleAt 2) →
    (∀ e, OnSide D 2 e → elen D e = sideLen D 2) ∧ (∀ e, OnSide D 0 e → elen D e ≠ sideLen D 2) ∧
      (∀ e, OnSide D 1 e → elen D e ≠ sideLen D 2)

theorem lemma75ii_proved : Lemma75iiStmt := by
  classical
  intro N D lam hirr hl0 hlam hpy hc1 hiso hang hright hirr2
  have hN : 0 < N := by
    have : (0 : ℝ) < N := by rw [← hlam]; positivity
    exact_mod_cast this
  have hB := lemma75iInputs'''_proved D hirr hl0 hlam hpy hc1 hiso hang hright hirr2
  obtain ⟨hA, hC⟩ := cornerStep_inputs D hpy hiso hang hright hirr2
  have hX := (l74_inputs_shape D hl0 hlam hpy hc1 hiso hang).1
  rcases cor73 D (sideLen D 2) hB hA hC with h | ⟨s0, -, s2⟩
  · exact h
  · exfalso
    obtain ⟨n0, E0, -, hE0, -, hsum0⟩ := side_edges_sum hN D 0
    have e0 : (0 : Fin 3) + 1 = 1 := by decide
    rw [e0, hX, Finset.sum_congr rfl (fun t _ => s0 _ (hE0 t))] at hsum0
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc1, mul_one] at hsum0
    exact hirr ⟨n0, by rw [hsum0]; simp⟩

/-- The N = 10 witness (`witness_instance`) satisfies (ii): an instance of `lemma75ii_proved`. -/
theorem witness_ii :
    ∃ D : CongruentDissection N10, (∀ e, OnSide D 2 e → elen D e = sideLen D 2) ∧
      (∀ e, OnSide D 0 e → elen D e ≠ sideLen D 2) ∧ (∀ e, OnSide D 1 e → elen D e ≠ sideLen D 2) := by
  obtain ⟨D, lam, hirr, hl0, hlam, hpy, hc1, hiso, hang, m1, hα, -⟩ := witness_instance
  exact ⟨D, lemma75ii_proved D hirr hl0 hlam hpy hc1 hiso hang m1 hα⟩

end Erdos634.Draft.BeesonL88

#print axioms Erdos634.Draft.BeesonL88.lemma75ii_proved
#print axioms Erdos634.Draft.BeesonL88.witness_ii
