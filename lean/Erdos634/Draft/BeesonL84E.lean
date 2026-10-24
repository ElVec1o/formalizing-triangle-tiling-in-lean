import Erdos634.Draft.BeesonL84C

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i) / BM-L75, STEP R1-R3 combined: `link_next` (a link `XY` is followed by a link `Y R`)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.1, 7.2 (i), Def. 6.1), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

`link_next`: for a congruent dissection by the right tile (`kR`, hypotenuse `c = sideLen D 2`, printed hypothesis `L71Hyp`), `NoRelation D`, and a link `XY` in the sense `LinkUse` (which every `LinkCPrint`, `LinkC'`
gives), there is `R` with `LinkCPrint D c Y R`.  The only hypotheses beyond the print: `NoRelation D` (to be proved from Lemma 7.4, R4) and the Lean reading `hc : c = dist (model pts (kR+1)) (model pts (kR+2))`, `hcs : c = sideLen D 2`
(the relation between the two normalisations of `c`).  No extra hypothesis `hLM`, `Q interior`, `y, z vertices`: all three are now derived (R1-R3).
`link_next_print`: the same with a `LinkCPrint X Y` hypothesis, so that links chain.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.EdgeWordConversion Erdos634.BeesonL71 Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonL71 Erdos634.Draft.BeesonL77
  Erdos634.Draft.BeesonL82 Erdos634.Draft.BeesonL83

namespace Erdos634.Draft.BeesonL84

variable {N : ℕ}

theorem link_next (D : CongruentDissection N) (kR : Fin 3) (hR : mA D kR = Real.pi / 2)
    (hH : L71Hyp (mA D (kR + 1)) (mA D (kR + 2))) {c : ℝ}
    (hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2))) (hcs : c = sideLen D 2) (hno : NoRelation D)
    {X Y : Plane} (hL : LinkUse D.toDissection c X Y) : ∃ R, LinkCPrint D.toDissection c Y R := by
  obtain ⟨hint, F, y, z, hpar, hx, hvy, hvz, hLM⟩ := lemma71_real_w D kR hR hH hc hL
  subst hcs
  exact link_of_mismatch_print D hno hint F y z hvy hvz hpar hx hLM

theorem link_next_print (D : CongruentDissection N) (kR : Fin 3) (hR : mA D kR = Real.pi / 2)
    (hH : L71Hyp (mA D (kR + 1)) (mA D (kR + 2))) {c : ℝ}
    (hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2))) (hcs : c = sideLen D 2) (hno : NoRelation D)
    {X Y : Plane} (hL : LinkCPrint D.toDissection c X Y) : ∃ R, LinkCPrint D.toDissection c Y R :=
  link_next D kR hR hH hc hcs hno (linkUse_of_linkCPrint hL)

end Erdos634.Draft.BeesonL84

#print axioms Erdos634.Draft.BeesonL84.link_next
#print axioms Erdos634.Draft.BeesonL84.link_next_print
