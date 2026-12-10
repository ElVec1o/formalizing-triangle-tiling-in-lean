import Erdos634.Draft.BeesonL73D
import Erdos634.Draft.BeesonMap36f

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i), Theorem 7.8, Corollary 7.9: CONDITIONAL on the named package `Lemma75iInputs`

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.5, Theorem 7.8, Corollary 7.9), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`Lemma75iInputs` is a Prop that PACKAGES the still-open inputs of `lemma75i_cond` for every dissection satisfying the hypotheses of `Lemma75iStmt`:
`BoundaryAnalogue` (not in the printed statement; rests on Lemma 7.2 (i) = `h_i`, unproved, and a boundary version of Lemmas 7.1/7.2), `CornerStep` at the corners `A`, `C`
(packages the single-tile corner argument with beta<alpha / alpha irrational), `|AB| = lam` and `|AC| = 2 a lam` (area / half-triangle; not formalized) and `hb` (`q >= 1`).
SUPERSEDED IN PART (note added 2026-11-23): the printed-form consequences are now proved without this package, `BeesonL86.lemma75iInputs'''_proved` (a smaller package), `lemma75iStmt_proved`, `thm78_proved`, `c79_two_proved`, and a real-tiling witness exists for the hypotheses of the smaller package, `BeesonL88C.witness_instance`.  The text below is the historical statement about THIS (larger) package `Lemma75iInputs`, which is not itself claimed true here.
WARNING: `Lemma75iInputs` is NOT known to be true.  In particular `hb` excludes the printed case `q = 0` (AB composed of `a` edges only), and there is no
real-tiling witness for any of its parts (no `LinkC'` witness).  So `lemma75iStmt_of_inputs`, `thm78_cond`, `c79_two_cond` are implications from an UNPROVED package; they are NOT
`Lemma75iStmt`, `thm78_real_full`, `c79_two_real` and must not be read as proving them.
-/

open Erdos634.Geometry Erdos634.Draft.BeesonFan9 Erdos634.EdgeWordConversion Erdos634.Draft.TheoremPConditional
  Erdos634.BeesonMap36 Erdos634.Draft.LaczFormal Erdos634.BeesonMap24c

namespace Erdos634.Draft.BeesonL73

/-- The packaged open inputs (see the docstring; NOT known to hold). -/
def Lemma75iInputs : Prop :=
  ∀ {N : ℕ} (D : CongruentDissection N) {lam : ℝ}, Irrational lam → 0 < lam → 2 * lam ^ 2 = N →
    sideLen D 0 ^ 2 + sideLen D 1 ^ 2 = sideLen D 2 ^ 2 → sideLen D 2 = 1 →
    dist (D.target.pts 0) (D.target.pts 1) = dist (D.target.pts 1) (D.target.pts 2) →
    D.target.angleAt 0 = D.model.angleAt 0 → D.model.angleAt 1 = Real.pi / 2 →
    IrrPi (D.model.angleAt 2) →
    BoundaryAnalogue D (sideLen D 2) ∧ CornerStep D (sideLen D 2) 0 ∧ CornerStep D (sideLen D 2) 2 ∧
      dist (D.target.pts 0) (D.target.pts 1) = lam ∧ dist (D.target.pts 2) (D.target.pts 0) = 2 * sideLen D 0 * lam ∧
      ∃ e, OnSide D 0 e ∧ elen D e ≠ sideLen D 0

theorem lemma75iStmt_of_inputs (hI : Lemma75iInputs) : Lemma75iStmt := by
  intro N D lam hirr hl0 hlam hpy hc1 hiso hang hright hirr2
  obtain ⟨hB, hA, hC, hX, hBase, hb⟩ := hI D hirr hl0 hlam hpy hc1 hiso hang hright hirr2
  exact lemma75i_cond D (N_pos D) hirr hl0 hlam hc1 hB hA hC hX hBase hb

theorem thm78_cond (hI : Lemma75iInputs) {N : ℕ} (D : CongruentDissection N)
    (hiso : ∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j) (hne : ¬ Equilateral D)
    {α β : ℝ} (ht : TileAngles D α β (Real.pi / 2)) : Thm78Conc N :=
  thm78_real_full (lemma75iStmt_of_inputs hI) D hiso hne ht

theorem c79_two_cond (hI : Lemma75iInputs) {N p : ℕ} (D : CongruentDissection N)
    (hiso : ∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j) (hne : ¬ Equilateral D)
    {α β : ℝ} (ht : TileAngles D α β (Real.pi / 2)) (hp : p.Prime) (hN : N = 2 * p) (h4 : p % 4 = 3) : N = 6 :=
  c79_two_real (lemma75iStmt_of_inputs hI) D hiso hne ht hp hN h4

end Erdos634.Draft.BeesonL73

#print axioms Erdos634.Draft.BeesonL73.lemma75iStmt_of_inputs
#print axioms Erdos634.Draft.BeesonL73.thm78_cond
#print axioms Erdos634.Draft.BeesonL73.c79_two_cond
