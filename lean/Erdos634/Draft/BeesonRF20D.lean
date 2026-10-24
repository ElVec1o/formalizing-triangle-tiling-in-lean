import Erdos634.Draft.BeesonRF20C
import Erdos634.Draft.BeesonRF19B

/-!
# Beeson 1206.2229 v4, Lemma 15 (propagation in `Gamma_a`), UNCONDITIONAL on a congruent dissection (chunk D)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Definition 4, Lemmas 14 and 15; Laczkovich's graph `Gamma_a`), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Labelling: the model vertex `1` carries `alpha` (`mA D 1`), so the model side opposite `alpha` is `a = sideLen D 2 = dist (pts 2) (pts 0)` (corpus convention of `BeesonL84E`/`BeesonL86D`).
Hypotheses (those of the printed Lemma 15): `3 alpha + 2 beta = pi` with `beta` the angle at vertex `2` or `0` (`hrel`), `alpha/pi` irrational (`hirr`, printed Lemma 1), no `a`-relation
(`hno : NoRelation D`).  The printed "ABC not similar to the tile" is not needed by the formal proof of these three bullets.
* `hnext_a`: bullet 1 (propagation): every `LinkCPrint` link `P Q` is followed by a link `Q R`.
* `lemma15_degrees_a`: bullet 2: every node has exactly one incoming and exactly one outgoing link.
* `lemma15_no_boundary_start_a`: bullet 3: no link starts at a point outside the interior of the target (in particular on its boundary).
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Draft.BeesonL71 Erdos634.Draft.BeesonL83 Erdos634.Draft.BeesonL77 Erdos634.EdgeWordConversion
  Erdos634.Draft.BeesonRF19

namespace Erdos634.Draft.BeesonRF20

variable {N : ℕ}

theorem sideLen_two_eq (D : CongruentDissection N) :
    sideLen D 2 = dist (D.model.pts (1 + 1)) (D.model.pts (1 + 2)) := rfl

theorem hnext_a (D : CongruentDissection N)
    (hrel : 3 * mA D 1 + 2 * mA D (1 + 1) = Real.pi ∨ 3 * mA D 1 + 2 * mA D (1 + 2) = Real.pi)
    (hirr : ¬ ∃ q : ℚ, mA D 1 = (q : ℝ) * Real.pi) (hno : NoRelation D) :
    ∀ X Y, LinkCPrint D.toDissection (sideLen D 2) X Y → ∃ R, LinkCPrint D.toDissection (sideLen D 2) Y R :=
  fun _ _ h => link_next_a_print D 1 hrel hirr (sideLen_two_eq D) rfl hno h

theorem lemma15_degrees_a (D : CongruentDissection N)
    (hrel : 3 * mA D 1 + 2 * mA D (1 + 1) = Real.pi ∨ 3 * mA D 1 + 2 * mA D (1 + 2) = Real.pi)
    (hirr : ¬ ∃ q : ℚ, mA D 1 = (q : ℝ) * Real.pi) (hno : NoRelation D) (v : Plane)
    (hv : (∃ X, LinkCPrint D.toDissection (sideLen D 2) X v) ∨ (∃ R, LinkCPrint D.toDissection (sideLen D 2) v R)) :
    (∃! X, LinkCPrint D.toDissection (sideLen D 2) X v) ∧ (∃! R, LinkCPrint D.toDissection (sideLen D 2) v R) :=
  lemma15_degrees D.toDissection (sideLen D 2) (hnext_a D hrel hirr hno) v hv

theorem lemma15_no_boundary_start_a (D : CongruentDissection N)
    (hrel : 3 * mA D 1 + 2 * mA D (1 + 1) = Real.pi ∨ 3 * mA D 1 + 2 * mA D (1 + 2) = Real.pi)
    (hirr : ¬ ∃ q : ℚ, mA D 1 = (q : ℝ) * Real.pi) (hno : NoRelation D) {q : Plane}
    (hq : q ∉ interior D.target.carrier) (hstart : ∃ r, LinkCPrint D.toDissection (sideLen D 2) q r) : False :=
  lemma15_no_boundary_start D.toDissection (sideLen D 2) (hnext_a D hrel hirr hno) hq hstart

end Erdos634.Draft.BeesonRF20

#print axioms Erdos634.Draft.BeesonRF20.hnext_a
#print axioms Erdos634.Draft.BeesonRF20.lemma15_degrees_a
#print axioms Erdos634.Draft.BeesonRF20.lemma15_no_boundary_start_a
