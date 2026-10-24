import Erdos634.Draft.BeesonColoring2Lemma12
import Erdos634.Draft.BeesonL10
import Erdos634.Draft.BeesonL10Wit77

/-!
# Beeson (arXiv 1206.2229v4) Lemma 12, printed proof, step 1: an even number of edge segments at every interior vertex

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 12 and Lemma 10), Laczkovich (DCG 48 (2012)),
Beeson-Zhang.  Formalization debt, not progress on the /goal outcomes.

Printed Lemma 12, first paragraph: at a vertex with angle sum `2 pi` the number of edge segments equals the number of tiles; at
a vertex with angle sum `pi` (inside a tile edge) it is the number of tiles plus one; by Lemma 10 the types are
`(2,2,2),(6,4,0),(4,3,1),(0,1,3)` resp. `(3,2,0),(1,1,1)`, and in all six cases the edge count is even.

Formalized here (the arithmetic and the Lean Lemma 10 bridge): `edgeCnt t` is the printed edge count of a vertex of type
`t = (n_alpha, n_beta, n_gamma)` (tiles `n+k+j`, plus one when `n + 2 j = 3`); `edgeCnt_even_of_type` (the six types);
`lemma12_even_edges` (every non-ABC tile vertex of a Lean `CongruentDissection`, through `lemma10`).
NOT here (named gaps, see internal working notes): "edges at v = tiles at v (+1)" as a
geometric statement, and the homotopy/path-parity invariance.
-/

namespace Erdos634.BeesonColoring3

open Erdos634.Geometry Erdos634.BeesonColoring Erdos634.BeesonColoring2 Erdos634.BeesonH1 Erdos634.Draft.FluxGridWitness

/-- printed edge count at a vertex of type `(n, k, j)`: the number of tiles, plus one if the angle sum is `pi`
(`n + 2 j = 3`, the vertex lies inside a tile edge). -/
def edgeCnt (t : ℕ × ℕ × ℕ) : ℕ := t.1 + t.2.1 + t.2.2 + (if t.1 + 2 * t.2.2 = 3 then 1 else 0)

theorem edgeCnt_even_of_type (t : ℕ × ℕ × ℕ)
    (h : t = (3, 2, 0) ∨ t = (1, 1, 1) ∨ t = (2, 2, 2) ∨ t = (6, 4, 0) ∨ t = (4, 3, 1) ∨ t = (0, 1, 3)) :
    Even (edgeCnt t) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [edgeCnt] <;> decide

/-- the six types are exactly the solutions with angle sum `pi` (`n+2j=3`, `k+j=2`) or `2 pi` (`n+2j=6`, `k+j=4`),
and the printed parity statement holds uniformly there. -/
theorem edgeCnt_even_of_sums (n k j : ℕ)
    (h : (n + 2 * j = 3 ∧ k + j = 2) ∨ (n + 2 * j = 6 ∧ k + j = 4)) : Even (edgeCnt (n, k, j)) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · show Even (n + k + j + (if n + 2 * j = 3 then 1 else 0))
    rw [if_pos h1]
    exact ⟨(n + k + j + 1) / 2, by omega⟩
  · have : ¬ (n + 2 * j = 3) := by omega
    show Even (n + k + j + (if n + 2 * j = 3 then 1 else 0))
    rw [if_neg this]
    exact ⟨(n + k + j) / 2, by omega⟩

theorem lemma12_even_edges {N : ℕ} (D : CongruentDissection N) {α β a b c : ℝ}
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (h : D.model.ThreeAlphaData α β a b c)
    (hns : ¬ Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) α β (2 * α + β)) :
    ∀ v ∈ cornerPts D.toDissection, v ∉ Set.range D.target.pts → Even (edgeCnt (vecAt D α β v)) := fun v hv hn =>
  edgeCnt_even_of_type _ ((lemma10 D hirr hrel h hns).1 v hv hn)

/-- Witness: every hypothesis of `lemma12_even_edges` holds on Beeson's 77-tiling. -/
theorem lemma12_even_edges_wit77 : ∃ D : CongruentDissection 77,
    ∀ v ∈ cornerPts D.toDissection, v ∉ Set.range D.target.pts → Even (edgeCnt (vecAt D α44 β44 v)) := by
  obtain ⟨D, h, e0, e1, e2, -, -, -⟩ := Erdos634.BeesonColoring.W77.exists_D77'
  refine ⟨D, lemma12_even_edges D α44_irr three_α_two_β h ?_⟩
  obtain ⟨-, -, -, hα, hβ⟩ := model_abc_pos h
  have hrel := three_α_two_β
  rw [e0, e1, e2]
  intro hT
  unfold Triple3 at hT
  rcases hT with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ <;>
    first | (exfalso; linarith) | exact α44_irr ⟨1 / 7, by push_cast; linarith⟩

end Erdos634.BeesonColoring3

#print axioms Erdos634.BeesonColoring3.edgeCnt_even_of_type
#print axioms Erdos634.BeesonColoring3.edgeCnt_even_of_sums
#print axioms Erdos634.BeesonColoring3.lemma12_even_edges
#print axioms Erdos634.BeesonColoring3.lemma12_even_edges_wit77
