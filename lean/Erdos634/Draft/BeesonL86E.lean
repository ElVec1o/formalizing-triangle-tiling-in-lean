import Erdos634.Draft.BeesonL86D
import Erdos634.Draft.BeesonL79A
import Erdos634.Draft.BeesonL85A

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i) / BM-L75: `Lemma75iInputs'''` PROVED (the open conjunct `BoundaryAnalogue` discharged), and its consequences

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemmas 7.1, 7.2, 7.4, 7.5, Corollary 7.3, Theorem 7.8), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

`lemma75iInputs'''_proved`: the package `BeesonL79.Lemma75iInputs'''` (irrational `lam`, `2 lam^2 = N`, right tile with `a^2 + b^2 = c^2`, `c = 1`, isosceles target with base angle the tile angle,
right angle at model vertex 1, `IrrPi (mA 2)` => `BoundaryAnalogue D (sideLen D 2)`) from `boundary_analogue` (`kR = 1`, `L71Hyp` from `IrrPi`, `alpha <> beta` from `IrrPi`, `c = sideLen D 2 = dist (model 2) (model 0)`,
`NoRelation D` from `noRelation_of_inputs`).  Then `lemma75iStmt_proved` (= `BeesonMap36f.Lemma75iStmt`), `thm78_proved`, `c79_two_proved`.
Caveats (not hidden): WITNESS (added 2026-10-24, internal working notes): the hypothesis package IS satisfied by a real tiling, `BeesonL88C.witness_instance` (N = 10 = 2(1^2+2^2), `lam = sqrt 5`, tile legs 1, 2, from `BeesonT710.thm710_ii_if 1 2` put in normal form by `BeesonMap36b.normal_form`; `IrrPi alpha` by Niven on `cos 2 alpha = -3/5`); the earlier statement here that no witness is known was WRONG.  Scope (gap S-1): the Lean statement is the irrational-angle branch (`IrrPi alpha` replaces the printed `beta <> pi/6`); rational `beta` is handled separately (`BeesonL87A`).  Printed conclusion (ii) is `BeesonL88D.lemma75ii_proved`;
the printed gaps of Def. 6.1 are handled as in `LinkCPrint` (BeesonL83A), see NOTES.md of internal working notes.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.BeesonFan4 Erdos634.EdgeWordConversion Erdos634.Draft.BeesonFan9 Erdos634.SideWall
  Erdos634.Draft.TheoremPConditional Erdos634.Draft.BeesonL73 Erdos634.Draft.BeesonL78 Erdos634.BeesonMap36 Erdos634.Draft.LaczFormal Erdos634.BeesonMap24c
  Erdos634.Draft.BeesonL79 Erdos634.Draft.BeesonL85 Erdos634.BeesonL71

namespace Erdos634.Draft.BeesonL86

theorem lemma75iInputs'''_proved : Lemma75iInputs''' := by
  intro N D lam hirr hl0 hlam hpy hc1 hiso hang hright hirr2
  have hN : 0 < N := by
    have : (0 : ℝ) < N := by rw [← hlam]; positivity
    exact_mod_cast this
  have hr : mA D 1 = Real.pi / 2 := hright
  have hs := mA_sum D
  have hγ : mA D 1 = mA D 0 + mA D 2 := by linarith
  have hαβ0 := hirr_of_irrPi D hirr2 hγ hr
  have hno := noRelation_of_inputs D hirr hl0 hlam hpy hc1 hiso hang hright hirr2
  have hαβ : mA D (1 + 1) ≠ mA D (1 + 2) := fun h => hαβ0 ⟨1, by
    have : mA D 2 = mA D 0 := h
    rw [this]; simp⟩
  have hH : L71Hyp (mA D (1 + 1)) (mA D (1 + 2)) := Or.inl hirr2
  exact boundary_analogue hN D 1 hr hαβ hH (c := sideLen D 2) rfl rfl hno

theorem lemma75iStmt_proved : Lemma75iStmt := lemma75iStmt_of_inputs''' lemma75iInputs'''_proved

theorem thm78_proved {N : ℕ} (D : CongruentDissection N)
    (hiso : ∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j) (hne : ¬ Equilateral D)
    {α β : ℝ} (ht : TileAngles D α β (Real.pi / 2)) : Thm78Conc N :=
  thm78_cond''' lemma75iInputs'''_proved D hiso hne ht

theorem c79_two_proved {N p : ℕ} (D : CongruentDissection N)
    (hiso : ∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j) (hne : ¬ Equilateral D)
    {α β : ℝ} (ht : TileAngles D α β (Real.pi / 2)) (hp : p.Prime) (hN : N = 2 * p) (h4 : p % 4 = 3) : N = 6 :=
  c79_two_cond''' lemma75iInputs'''_proved D hiso hne ht hp hN h4

end Erdos634.Draft.BeesonL86

#print axioms Erdos634.Draft.BeesonL86.lemma75iInputs'''_proved
#print axioms Erdos634.Draft.BeesonL86.lemma75iStmt_proved
#print axioms Erdos634.Draft.BeesonL86.thm78_proved
#print axioms Erdos634.Draft.BeesonL86.c79_two_proved
