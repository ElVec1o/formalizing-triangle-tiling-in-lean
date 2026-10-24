import Erdos634.Draft.LaczPathParityB

/-!
# Path parity, missing lemma 1: every interior vertex fan has an even number of tiles (NOTE, UNAUDITED)

Credit: Michael Beeson (Lemma 12, Lemma 10), Laczkovich (DCG 48 (2012)), Beeson-Zhang.  Formalization debt, not progress on /goal.
`interior_spokes_even` is existential in `p q`, so the tile count is rederived: `card AtV = edgeCnt (vecAt ..)` (same argument as
`interior_spokes_eq_edgeCnt`, without spokes), then `edgeCnt_even_of_type` (Lemma 10).
-/

open scoped Classical

namespace Erdos634.Draft.LaczPathParityC

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph Erdos634.BeesonColoring Erdos634.BeesonColoring3 Erdos634.Draft.BeesonFan
open Erdos634.Draft.LaczPathParityB

theorem card_atV_eq_edgeCnt {N : ℕ} (D : CongruentDissection N) {α β a b c : ℝ}
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (h : D.model.ThreeAlphaData α β a b c)
    {v : Plane} (hvc : v ∈ cornerPts D.toDissection) (hint : v ∈ interior D.target.carrier) :
    Fintype.card (AtV D.toDissection v) = edgeCnt (vecAt D α β v) := by
  obtain ⟨ha, hb, -, hαpos, hβpos⟩ := model_abc_pos h
  obtain ⟨σ, hmα, hmβ, hmγ⟩ := relabelled D h
  set D' := D.relabelModel σ with hD'
  have hπ := Real.pi_pos
  have hαβ : α ≠ β := fun e => hirr ⟨1 / 5, by push_cast; linarith⟩
  have hαγ : α ≠ 2 * α + β := by intro e; linarith
  have hαπ : α ≠ Real.pi := by intro e; linarith
  have hα2π : α ≠ 2 * Real.pi := by intro e; linarith
  have hα0 : α ≠ 0 := hαpos.ne'
  have hβγ : β ≠ 2 * α + β := by intro e; linarith
  have hβπ : β ≠ Real.pi := by intro e; linarith
  have hβ2π : β ≠ 2 * Real.pi := by intro e; linarith
  have hβ0 : β ≠ 0 := hβpos.ne'
  have hγπ : 2 * α + β ≠ Real.pi := by intro e; linarith
  have hγ2π : 2 * α + β ≠ 2 * Real.pi := by intro e; linarith
  have hγ0 : 2 * α + β ≠ 0 := by intro e; linarith
  have hπ2π : Real.pi ≠ 2 * Real.pi := by intro e; linarith
  have hπ0 : Real.pi ≠ 0 := hπ.ne'
  have h2π0 : 2 * Real.pi ≠ 0 := by intro e; linarith
  obtain ⟨j', -, hj⟩ := Finset.mem_biUnion.mp hvc
  obtain ⟨m, -, hm⟩ := Finset.mem_image.mp hj
  have hvert : ∃ i k, (D.toDissection.tile i).pts k = v := ⟨j', m, hm⟩
  refine (card_atV_interior D' α β (2 * α + β) hmα hmβ hmγ hαβ hαγ hβγ hαπ hβπ hγπ hα0 hβ0 hγ0 hint j' m hm).trans ?_
  have fig := congruentDissection_interior_figure_at_corner D' α β (2 * α + β) hαβ hαγ hαπ hα2π
    hα0 hβγ hβπ hβ2π hβ0 hγπ hγ2π hγ0 hπ2π hπ0 h2π0 hmα hmβ hmγ rfl hrel hirr hint j' m hm
  rcases fig with ⟨e0, ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩⟩ | ⟨e0, ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩⟩ <;>
    (unfold vecAt edgeCnt; erw [e0, e1, e2, e3]; norm_num)


/-- **Missing lemma 1.**  In a congruent dissection satisfying Beeson's hypotheses every interior tiling vertex carries an even
number of tiles: `InteriorFansEven`. -/
theorem interiorFansEven {N : ℕ} (D : CongruentDissection N) {α β a b c : ℝ}
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (h : D.model.ThreeAlphaData α β a b c)
    (hns : ¬ Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) α β (2 * α + β)) :
    InteriorFansEven D.toDissection := by
  intro v hint hvert
  obtain ⟨i, k, hk⟩ := hvert
  have hvc : v ∈ cornerPts D.toDissection := hk ▸ mem_cornerPts D.toDissection i k
  have hnot : v ∉ Set.range D.target.pts := by
    rintro ⟨k, rfl⟩
    exact Erdos634.Geometry.Dissection.target_vertex_not_interior D.target k hint
  rw [card_atV_eq_edgeCnt D hirr hrel h hvc hint]
  exact edgeCnt_even_of_type _ ((lemma10 D hirr hrel h hns).1 v hvc hnot)

end Erdos634.Draft.LaczPathParityC

#print axioms Erdos634.Draft.LaczPathParityC.interiorFansEven
