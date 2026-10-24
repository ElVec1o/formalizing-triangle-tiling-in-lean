import Erdos634.Draft.BeesonRF25B
import Erdos634.Draft.BeesonRF19B

/-!
# Beeson-Zhang (arXiv 2604.01314v1) Lemma 3.4 assembled: degrees one and no link of `Gamma_c` starts at the boundary (chunk C)

NOTE, UNAUDITED.  Credit: Beeson-Zhang (arXiv 2604.01314v1, Lemma 3.4, proof by the degree count), Michael Beeson (1206.1974 v7, Def. 6.1; 1206.2229 v4 Lemma 15 for the shape), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Printed Lemma 3.4 (as used here): in a tiling of a triangle by `(alpha, beta, gamma = 2 pi / 3)`, no link of `Gamma_c` (a `c/non-c` maximal segment) emanates from a point not in the interior of the target.
Proof printed: out-degree `>= 1` at the head of a link (Lemma 3.1), in-degree `<= 1`, degree balance, and a boundary vertex has no incoming link.  Here:
* `hnext_obt` (hout, hence propagation): `link_next_obt` (chunk B), using Lemma 3.1 in the form `lemma122_fan_v` (chunk A);
* `lemma34_indeg` (hin): `BeesonRF19.lemma15_indeg` (tail uniqueness, `BeesonL85G`; no hypothesis);
* `lemma34_degrees`: every head or tail has exactly one incoming and one outgoing link (`BeesonRF19.lemma15_degrees`);
* `lemma34_no_boundary_start` (hmix and the boundary case, together): no link starts at a point outside the interior of the target (`BeesonRF19.lemma15_no_boundary_start`, Lemma 14 of `BeesonRF19A`).
Hypotheses: `gamma = mA D kR = 2 pi / 3`; `alpha/pi` irrational (printed standing assumption); `NoRelation D` (no relation `j c = u a + v b`, `c = sideLen D 2`); `hcs : c = sideLen D 2`.
These are the printed hypotheses plus the corpus normalisation `hcs`; `NoRelation D` is not discharged here (it is a separate printed lemma).
-/

namespace Erdos634.Draft.BeesonRF25

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Draft.BeesonL71 Erdos634.Draft.BeesonL83 Erdos634.Draft.BeesonL77 Erdos634.EdgeWordConversion

variable {N : ℕ}

theorem hnext_obt (D : CongruentDissection N) (kR : Fin 3) (hR : mA D kR = 2 * Real.pi / 3)
    (hirr : ¬ ∃ q : ℚ, mA D (kR + 1) = (q : ℝ) * Real.pi) {c : ℝ}
    (hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2))) (hcs : c = sideLen D 2) (hno : NoRelation D) :
    ∀ X Y, LinkCPrint D.toDissection c X Y → ∃ R, LinkCPrint D.toDissection c Y R :=
  fun _ _ h => link_next_obt_print D kR hR hirr hc hcs hno h

theorem lemma34_indeg (D : CongruentDissection N) (c : ℝ) {X X' Y : Plane} (h : LinkCPrint D.toDissection c X Y)
    (h' : LinkCPrint D.toDissection c X' Y) : X = X' :=
  Erdos634.Draft.BeesonRF19.lemma15_indeg D.toDissection c h h'

theorem lemma34_degrees (D : CongruentDissection N) (kR : Fin 3) (hR : mA D kR = 2 * Real.pi / 3)
    (hirr : ¬ ∃ q : ℚ, mA D (kR + 1) = (q : ℝ) * Real.pi) {c : ℝ}
    (hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2))) (hcs : c = sideLen D 2) (hno : NoRelation D) (v : Plane)
    (hv : (∃ X, LinkCPrint D.toDissection c X v) ∨ (∃ R, LinkCPrint D.toDissection c v R)) :
    (∃! X, LinkCPrint D.toDissection c X v) ∧ (∃! R, LinkCPrint D.toDissection c v R) :=
  Erdos634.Draft.BeesonRF19.lemma15_degrees D.toDissection c (hnext_obt D kR hR hirr hc hcs hno) v hv

/-- **Z-L3.4**: no link of `Gamma_c` starts at a point outside the interior of the target (in particular on its boundary). -/
theorem lemma34_no_boundary_start (D : CongruentDissection N) (kR : Fin 3) (hR : mA D kR = 2 * Real.pi / 3)
    (hirr : ¬ ∃ q : ℚ, mA D (kR + 1) = (q : ℝ) * Real.pi) {c : ℝ}
    (hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2))) (hcs : c = sideLen D 2) (hno : NoRelation D) {q : Plane}
    (hq : q ∉ interior D.target.carrier) (hstart : ∃ r, LinkCPrint D.toDissection c q r) : False :=
  Erdos634.Draft.BeesonRF19.lemma15_no_boundary_start D.toDissection c (hnext_obt D kR hR hirr hc hcs hno) hq hstart

end Erdos634.Draft.BeesonRF25

#print axioms Erdos634.Draft.BeesonRF25.hnext_obt
#print axioms Erdos634.Draft.BeesonRF25.lemma34_indeg
#print axioms Erdos634.Draft.BeesonRF25.lemma34_degrees
#print axioms Erdos634.Draft.BeesonRF25.lemma34_no_boundary_start
