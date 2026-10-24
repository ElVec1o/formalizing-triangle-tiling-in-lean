import Erdos634.Draft.BeesonMap24b
import Erdos634.EdgeWordConversion
import Erdos634.CellCoord
import Erdos634.CertCoord

/-!
# VertexFan 2, part 3: the edge-count hypotheses of Beeson Lemma 7.4 as a THEOREM on a real dissection

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Lemma 7.4), Beeson-Rosu, Zhang, Laczkovich (DCG 48 (2012)), Paliy.
Formalization debt, not progress on the /goal outcomes.

`BeesonMap24b.l74_core` took the counts `(p,q,r)`, `(s,t,u)` of the tile edges along the two sides `AB`, `AC` as hypotheses.  Here they are
produced by `EdgeWordConversion.side_walk_congruent` for a real `CongruentDissection`:
`l74_real`.  Still HYPOTHESES (printed geometric setting, not derived here): `|AB| = lambda` (area equation `2 X^2 = N` plus the
isosceles shape) and `|CA| = 2 a lambda` (right triangle `ABM`), the tile sides being `(a,b,1)` with `a = sideLen D 0`, `b = sideLen D 1`,
`sideLen D 2 = 1`.  The geometric part of the printed proof (`2 alpha = m beta`, Lemma 4.3) is not here either.
`l74_ladder_witness`: all hypotheses hold on the 4-tile subdivision of the right isosceles triangle with legs `sqrt 2`.
-/

open IntermediateField Erdos634.Geometry Erdos634.EdgeWordConversion Erdos634.BeesonMap24b

namespace Erdos634.BeesonFan2

variable {N : ℕ}

theorem l74_real (D : CongruentDissection N) {lam : ℝ} (hirr : Irrational lam) (hlam : 2 * lam ^ 2 = N)
    (hc : sideLen D 2 = 1)
    (hAB : dist (D.target.pts 0) (D.target.pts (0 + 1)) = lam)
    (hAC : dist (D.target.pts 2) (D.target.pts (2 + 1)) = 2 * sideLen D 0 * lam) :
    ((sideLen D 0 ∈ adjoin ℚ {lam} ∧ sideLen D 1 ∈ adjoin ℚ {lam}) ∨
      (∃ p q r s t u : ℕ, q = 0 ∧ t = 0 ∧ s = 0 ∧ r = 0 ∧ 0 < p ∧ sideLen D 0 = lam / p ∧ sideLen D 0 ∈ adjoin ℚ {lam})) := by
  obtain ⟨p, q, r, h1, -⟩ := side_walk_congruent D 0
  obtain ⟨s, t, u, h2, -⟩ := side_walk_congruent D 2
  rw [hAB, hc] at h1
  rw [hAC, hc] at h2
  have := l74_core hirr hlam (p := p) (q := q) (r := r) (s := s) (t := t) (u := u) (a := sideLen D 0) (b := sideLen D 1)
    (by linarith) (by linarith)
  rcases this with h | ⟨hq, ht, hs, hr, hp, ha, hmem⟩
  · exact Or.inl h
  · exact Or.inr ⟨p, q, r, s, t, u, hq, ht, hs, hr, hp, ha, hmem⟩

end Erdos634.BeesonFan2

#print axioms Erdos634.BeesonFan2.l74_real
