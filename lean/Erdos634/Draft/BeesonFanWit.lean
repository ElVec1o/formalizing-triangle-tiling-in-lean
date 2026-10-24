import Erdos634.Draft.BeesonFanVertex
import Erdos634.Draft.LaczFormalGraphWit

/-!
# VertexFan, part 4: witnesses (hypotheses satisfiable)

NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012), Sect. 4), Beeson (arXiv 1206.2229).  Formalization debt, not progress on the /goal.

`interior_fan_witness`: the centroid 3-split of a triangle has an interior tiling vertex and `interior_fan_spokes` applies
(only `card spokes = card tiles at V > 0` is asserted).  `side_fan_witness`: the altitude 2-split of the equilateral triangle, vertex
at the midpoint of a side: spokes = tiles + 1.
-/

open scoped Classical

namespace Erdos634.Draft.BeesonFan

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph

theorem interior_fan_witness :
    ∃ (D : Dissection 3) (V : Plane) (p q : AtV D V → V2) (e : ℕ → AtV D V),
      0 < Fintype.card (AtV D V) ∧ (∀ n, Par (p (e (n + 1))) (q (e n))) ∧
      (spokes p q).card = Fintype.card (AtV D V) ∧ ∑ s, wd (p s) (q s) = 2 * Real.pi := by
  obtain ⟨D, V, hV, hvert, -⟩ := centroid_dissection_witness
  obtain ⟨p, q, e, -, -, -, hpar, -, -, -, hcard, hsum, -⟩ := interior_fan_spokes D V hV hvert
  obtain ⟨i0, k0, hk0⟩ := hvert
  have : Nonempty (AtV D V) := ⟨⟨i0, hk0 ▸ subset_convexHull ℝ _ ⟨k0, rfl⟩⟩⟩
  exact ⟨D, V, p, q, e, Fintype.card_pos, hpar, hcard, hsum⟩

theorem side_fan_witness :
    ∃ (D : Dissection 2) (V : Plane) (p q : AtV D V → V2),
      (spokes p q).card = Fintype.card (AtV D V) + 1 ∧ ∑ s, wd (p s) (q s) = Real.pi := by
  obtain ⟨D, V, m, h0, hpos, hvert⟩ := side_dissection_witness
  obtain ⟨pT, p, q, e, -, -, -, -, -, hcard, hsum⟩ := side_fan_spokes D V m h0 hpos hvert
  exact ⟨D, V, p, q, hcard, hsum⟩

end Erdos634.Draft.BeesonFan

#print axioms Erdos634.Draft.BeesonFan.interior_fan_witness
#print axioms Erdos634.Draft.BeesonFan.side_fan_witness
