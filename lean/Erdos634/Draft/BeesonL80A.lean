import Erdos634.Draft.BeesonL77H
import Erdos634.Draft.BeesonL79A

/-!
# Beeson 1206.1974 v7, Lemma 7.2 (i) / Cor. 7.3: NoRelation made EXPLICIT (BeesonL80A)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2 (i), Cor. 7.3, Lemma 7.5), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Audit finding G1/G8/G10 (internal audit, DEEP PASS D3, D7): `BeesonL77.LinkOfMismatch D c` carries no no-relation hypothesis, whereas the printed Lemma 7.2 (i) assumes there is none (relation `j c = u a + v b`); it is not claimed here that the unrestricted statement is false.  Here the hypothesis is stated and carried:
* `NoRelationAt D c` : no relation `j c = u a + v b` (`j > 0`); `NoRelation D = NoRelationAt D (sideLen D 2)` by `Iff.rfl`.
* `LinkOfMismatch' D c` : `NoRelationAt D c →` the old statement.   `h_i_of_mismatch'` takes `NoRelationAt D c` explicitly.
* `Lemma75iInputsNR` : the package `Lemma75iInputs'''` with `NoRelation D` as an explicit antecedent of `BoundaryAnalogue`.
`Lemma75iInputs'''` implies `Lemma75iInputsNR` (weaker); the converse needed NoRelation derived from the other hypotheses.  Superseded: `Lemma75iInputs'''` is proved unconditionally in `BeesonL86E` (`lemma75iInputs'''_proved`), so `Lemma75iInputsNR` also follows; this file is not imported by that chain (only by `AllV2g`).
-/

open Erdos634.Geometry Erdos634.EdgeWordConversion Erdos634.Draft.TheoremPConditional Erdos634.Draft.BeesonL77 Erdos634.Draft.BeesonL79 Erdos634.Draft.BeesonL73 Erdos634.Draft.BeesonL71 Erdos634.BeesonMap22a Erdos634.BeesonL71
  Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.BeesonL80

variable {N : ℕ}

/-- No relation `j c = u a + v b`, `j > 0`, for an arbitrary candidate `c`. -/
def NoRelationAt (D : CongruentDissection N) (c : ℝ) : Prop :=
  ¬ ∃ j u v : ℕ, 0 < j ∧ (j : ℝ) * c = u * sideLen D 0 + v * sideLen D 1

theorem noRelationAt_iff (D : CongruentDissection N) : NoRelationAt D (sideLen D 2) ↔ NoRelation D := Iff.rfl

/-- `LinkOfMismatch` with the printed no-relation hypothesis stated. -/
def LinkOfMismatch' (D : CongruentDissection N) (c : ℝ) : Prop :=
  NoRelationAt D c → LinkOfMismatch D c

theorem linkOfMismatch'_of (D : CongruentDissection N) (c : ℝ) (h : LinkOfMismatch D c) : LinkOfMismatch' D c := fun _ => h

theorem h_i_of_mismatch' (D : CongruentDissection N) (kR : Fin 3) (hR : mA D kR = Real.pi / 2)
    (hαβ : mA D (kR + 1) ≠ mA D (kR + 2)) (hH : L71Hyp (mA D (kR + 1)) (mA D (kR + 2))) {c : ℝ}
    (hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2))) (hNR : NoRelationAt D c) (hLM : LinkOfMismatch' D c) :
    ∀ P Q : Plane, LinkC' D.toDissection c P Q → ∃ R, LinkC' D.toDissection c Q R :=
  h_i_of_mismatch D kR hR hαβ hH hc (hLM hNR)

/-- The package with `NoRelation D` an explicit antecedent. -/
def Lemma75iInputsNR : Prop :=
  ∀ {N : ℕ} (D : CongruentDissection N) {lam : ℝ}, Irrational lam → 0 < lam → 2 * lam ^ 2 = N →
    sideLen D 0 ^ 2 + sideLen D 1 ^ 2 = sideLen D 2 ^ 2 → sideLen D 2 = 1 →
    dist (D.target.pts 0) (D.target.pts 1) = dist (D.target.pts 1) (D.target.pts 2) →
    D.target.angleAt 0 = D.model.angleAt 0 → D.model.angleAt 1 = Real.pi / 2 →
    IrrPi (D.model.angleAt 2) → NoRelation D →
    BoundaryAnalogue D (sideLen D 2)

theorem inputsNR_of_inputs''' (h : Lemma75iInputs''') : Lemma75iInputsNR := by
  intro N D lam hirr hl0 hlam hpy hc1 hiso hang hright hirr2 _
  exact h D hirr hl0 hlam hpy hc1 hiso hang hright hirr2

end Erdos634.Draft.BeesonL80

#print axioms Erdos634.Draft.BeesonL80.h_i_of_mismatch'
#print axioms Erdos634.Draft.BeesonL80.inputsNR_of_inputs'''
