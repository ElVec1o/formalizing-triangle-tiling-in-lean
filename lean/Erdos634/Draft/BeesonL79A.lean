import Erdos634.Draft.BeesonL78A

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i): the package `Lemma75iInputs'''` (`BoundaryAnalogue` discharged in `BeesonL86E`)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.5, Thm 7.8, Cor 7.9), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`Lemma75iInputs'''` is `Lemma75iInputs''` with the `hb` conjunct removed.  `hb` is derived by `BeesonL78.hb_of_apex`; its extra inputs
(`mA 1 = mA 0 + mA 2`, `tA 1 = 2 mA 2`, non-rationality of `mA 2 / mA 0`) are DERIVED from the hypotheses already in the package
(right angle at model vertex 1, isosceles target, `tA 0 = mA 0`, `IrrPi (mA 2)`), so NO new irrationality hypothesis is added beyond `IrrPi`.
`BoundaryAnalogue` is discharged in `BeesonL86E.lemma75iInputs'''_proved`; this file defines the package and the reductions.  The conjunct `BoundaryAnalogue D (sideLen D 2)` has content: `LinkOfMismatch` at a boundary vertex (maximal run of `c` edges; far partition
has an edge starting at Q; `LinkC'` clauses for QR and left-maximality), `h_i` (Lemma 7.2 (i)), no `LinkC'` witness, and the printed gap in Cor 7.3.
Witness (added 2026-10-24, internal notes; the earlier claim here that none is known was WRONG): `BeesonL88C.witness_instance`, a real tiling with N = 10, `lam = sqrt 5`, irrational alpha with isosceles target, satisfies every hypothesis of this package.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.BeesonFan4 Erdos634.EdgeWordConversion Erdos634.Draft.BeesonFan9 Erdos634.SideWall
  Erdos634.Draft.TheoremPConditional Erdos634.Draft.BeesonL73 Erdos634.Draft.BeesonL78 Erdos634.BeesonMap36 Erdos634.Draft.LaczFormal Erdos634.BeesonMap24c

namespace Erdos634.Draft.BeesonL79

/-- Only `BoundaryAnalogue` remains open. -/
def Lemma75iInputs''' : Prop :=
  ∀ {N : ℕ} (D : CongruentDissection N) {lam : ℝ}, Irrational lam → 0 < lam → 2 * lam ^ 2 = N →
    sideLen D 0 ^ 2 + sideLen D 1 ^ 2 = sideLen D 2 ^ 2 → sideLen D 2 = 1 →
    dist (D.target.pts 0) (D.target.pts 1) = dist (D.target.pts 1) (D.target.pts 2) →
    D.target.angleAt 0 = D.model.angleAt 0 → D.model.angleAt 1 = Real.pi / 2 →
    IrrPi (D.model.angleAt 2) →
    BoundaryAnalogue D (sideLen D 2)

theorem inputs''_of_inputs''' (h : Lemma75iInputs''') : Lemma75iInputs'' := by
  intro N D lam hirr hl0 hlam hpy hc1 hiso hang hright hirr2
  refine ⟨h D hirr hl0 hlam hpy hc1 hiso hang hright hirr2, ?_⟩
  have hr : mA D 1 = Real.pi / 2 := hright
  have hs := mA_sum D
  have hγ : mA D 1 = mA D 0 + mA D 2 := by linarith
  have hirr' := hirr_of_irrPi D hirr2 hγ hr
  have h0 : tA D 0 = mA D 0 := hang
  have h2 : tA D 2 = tA D 0 := by
    have hbaseeq : EuclideanGeometry.angle (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) =
        EuclideanGeometry.angle (D.target.pts 1) (D.target.pts 2) (D.target.pts 0) :=
      EuclideanGeometry.angle_eq_angle_of_dist_eq (by rw [dist_comm]; exact hiso)
    have : tA D 2 = EuclideanGeometry.angle (D.target.pts 0) (D.target.pts 2) (D.target.pts 1) := rfl
    rw [this, EuclideanGeometry.angle_comm]
    exact hbaseeq.symm
  have ht := tA_sum D
  have htA : tA D 1 = 2 * mA D 2 := by linarith
  exact hb_of_apex D hirr' hγ htA hpy

theorem lemma75iStmt_of_inputs''' (h : Lemma75iInputs''') : Lemma75iStmt :=
  lemma75iStmt_of_inputs'' (inputs''_of_inputs''' h)

theorem thm78_cond''' (h : Lemma75iInputs''') {N : ℕ} (D : CongruentDissection N)
    (hiso : ∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j) (hne : ¬ Equilateral D)
    {α β : ℝ} (ht : TileAngles D α β (Real.pi / 2)) : Thm78Conc N :=
  thm78_real_full (lemma75iStmt_of_inputs''' h) D hiso hne ht

theorem c79_two_cond''' (h : Lemma75iInputs''') {N p : ℕ} (D : CongruentDissection N)
    (hiso : ∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j) (hne : ¬ Equilateral D)
    {α β : ℝ} (ht : TileAngles D α β (Real.pi / 2)) (hp : p.Prime) (hN : N = 2 * p) (h4 : p % 4 = 3) : N = 6 :=
  c79_two_real (lemma75iStmt_of_inputs''' h) D hiso hne ht hp hN h4

end Erdos634.Draft.BeesonL79

#print axioms Erdos634.Draft.BeesonL79.inputs''_of_inputs'''
#print axioms Erdos634.Draft.BeesonL79.lemma75iStmt_of_inputs'''
#print axioms Erdos634.Draft.BeesonL79.thm78_cond'''
#print axioms Erdos634.Draft.BeesonL79.c79_two_cond'''
