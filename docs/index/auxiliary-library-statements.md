# Auxiliary library statements (no single paper item)

Lemmas used by the formalizations of Beeson's papers.

[Back to the index](../INDEX.md). How to check a row: [CHECKING.md](../CHECKING.md). All reads are internal; no outside check.

| Item | Status | Statement read | Lean declarations | Axioms | Witness | Pending (not yet approved) | Remarks |
|---|---|---|---|---|---|---|---|
| B-L12-edges<br><sub>edge count equals tile count at a vertex</sub> | DONE-WITH-HYPOTHESIS | none recorded | `Erdos634.Draft.BeesonFan.interior_spokes_eq_edgeCnt`<br>`Erdos634.Draft.BeesonFan.side_spokes_eq_edgeCnt` | all standard | `Erdos634.BeesonColoring3.lemma12_even_edges_wit77`<br>Limited: Only a parity form of the hypotheses is witnessed. |  |  |
| VF-fan | DONE | none recorded | `Erdos634.Draft.BeesonFan.interior_fan_spokes`<br>`Erdos634.Draft.BeesonFan.side_fan_spokes`<br>`Erdos634.Draft.BeesonFan.shared_ray` | all standard | none recorded |  |  |
| VF-corner | DONE | none recorded | `Erdos634.Draft.BeesonFan.corner_fan_spokes` | all standard | `Erdos634.Draft.BeesonFan.corner_fan_witness` |  |  |
| VF-linear | DONE | none recorded | `Erdos634.Draft.LaczFormal.RG.fan_linear` | all standard | none recorded |  |  |
| T-SEG<br><sub>walking along an interior segment</sub> | DONE-WITH-HYPOTHESIS | none recorded (the record marks it unaudited) | `Erdos634.BeesonSegWalk.seg_succ`<br>`Erdos634.BeesonSegWalk.seg_pred`<br>`Erdos634.BeesonSegWalk.seg_chain_adj`<br>`Erdos634.BeesonSegWalk.interior_segment_walk` | all standard | `Erdos634.BeesonSegWalk.interior_segment_walk_witness` |  |  |
| BRIDGE | DONE | none recorded | `Erdos634.Draft.BeesonFan9.side_counts`<br>`Erdos634.Draft.BeesonFan9.elen_cases` | all standard | `Erdos634.Draft.BeesonFan9.side_counts_hyps_witness` |  |  |

## Details

Given for theorems, for every entry with a restriction, and for entries with notes. "Hypotheses" are the binders of proposition type exactly as Lean prints them (white space collapsed). Data binders (the tiling, angles, numbers) are not repeated. A short list can hide strong assumptions inside a structure or a definition: read those definitions too.

### B-L12-edges (edge count equals tile count at a vertex)

* Entry `B-L12-edges`. Status: DONE-WITH-HYPOTHESIS. Statement read: none recorded.
* Assumptions and limits: Covers interior vertices and boundary non-corner vertices; corner vertices and the parity of paths are not included.
* Witness: `Erdos634.BeesonColoring3.lemma12_even_edges_wit77`; Limited: Only a parity form of the hypotheses is witnessed.
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.BeesonFan.interior_spokes_eq_edgeCnt` in `lean/Erdos634/Draft/BeesonFanLemma12.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hirr : ¬∃ r, α = ↑r * Real.pi
  hrel : 3 * α + 2 * β = Real.pi
  h : D.model.ThreeAlphaData α β a b c
  hvc : v ∈ Erdos634.Geometry.cornerPts D.toDissection
  hint : v ∈ interior D.target.carrier
conclusion:
  ∃ p q e, (∀ (s : Erdos634.Draft.LaczFormal.Graph.AtV D.toDissection v), Erdos634.Draft.LaczFormal.Graph.SecOK (p s) (q s)) ∧ (∀ (n : ℕ), Erdos634.Draft.LaczFormal.Graph.Par (p (e (n + 1))) (q (e n))) ∧ ∑ s, Erdos634.Draft.LaczFormal.Graph.wd (p s) (q s) = 2 * Real.pi ∧ (Erdos634.Draft.BeesonFan.spokes p q).card = Erdos634.BeesonColoring3.edgeCnt (Erdos634.BeesonColoring.vecAt D α β v)
```

`Erdos634.Draft.BeesonFan.side_spokes_eq_edgeCnt` in `lean/Erdos634/Draft/BeesonFanLemma12.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hirr : ¬∃ r, α = ↑r * Real.pi
  hrel : 3 * α + 2 * β = Real.pi
  h : D.model.ThreeAlphaData α β a b c
  hvc : v ∈ Erdos634.Geometry.cornerPts D.toDissection
  hfr : v ∈ frontier D.target.carrier
  hnv : v ∉ Set.range D.target.pts
conclusion:
  ∃ p q, (∀ (s : Erdos634.Draft.LaczFormal.Graph.AtV D.toDissection v), Erdos634.Draft.LaczFormal.Graph.SecOK (p s) (q s)) ∧ ∑ s, Erdos634.Draft.LaczFormal.Graph.wd (p s) (q s) = Real.pi ∧ (Erdos634.Draft.BeesonFan.spokes p q).card = Erdos634.BeesonColoring3.edgeCnt (Erdos634.BeesonColoring.vecAt D α β v)
```

### T-SEG (walking along an interior segment)

* Entry `T-SEG`. Status: DONE-WITH-HYPOTHESIS. Statement read: none recorded (the record marks it unaudited).
* Assumptions and limits: One side of the segment per application; assumes no tile interior meets the open segment. Records: the ordered list is not constructed.
* Witness: `Erdos634.BeesonSegWalk.interior_segment_walk_witness`

`Erdos634.BeesonSegWalk.seg_succ` in `lean/Erdos634/Draft/BeesonSegWalkA.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hs : 0 ≤ s
  hb : ∀ i ∈ part, 0 ≤ l i ∧ l i < r i ∧ r i ≤ s
  hd : ∀ i ∈ part, ∀ j ∈ part, i ≠ j → r i ≤ l j ∨ r j ≤ l i
  hsum : ∑ i ∈ part, (r i - l i) = s
  a : i ∈ part
  a : r i < s
conclusion:
  ∃ j ∈ part, l j = r i
```

`Erdos634.BeesonSegWalk.seg_pred` in `lean/Erdos634/Draft/BeesonSegWalkA.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hs : 0 ≤ s
  hb : ∀ i ∈ part, 0 ≤ l i ∧ l i < r i ∧ r i ≤ s
  hd : ∀ i ∈ part, ∀ j ∈ part, i ≠ j → r i ≤ l j ∨ r j ≤ l i
  hsum : ∑ i ∈ part, (r i - l i) = s
  a : i ∈ part
  a : 0 < l i
conclusion:
  ∃ j ∈ part, r j = l i
```

`Erdos634.BeesonSegWalk.seg_chain_adj` in `lean/Erdos634/Draft/BeesonSegWalkB.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hXY : X ≠ Y
  hP : ∀ i ∈ part, P i ∈ segment ℝ X Y
  hQ : ∀ i ∈ part, Q i ∈ segment ℝ X Y
  hne : ∀ i ∈ part, P i ≠ Q i
  hdisj : ∀ i ∈ part, ∀ j ∈ part, i ≠ j → (segment ℝ (P i) (Q i) ∩ segment ℝ (P j) (Q j)).Subsingleton
  hsum : ∑ i ∈ part, dist (P i) (Q i) = dist X Y
  a : i ∈ part
  a : Z = P i ∨ Z = Q i
  a : Z ≠ X
  a : Z ≠ Y
conclusion:
  ∃ j ∈ part, j ≠ i ∧ (Z = P j ∨ Z = Q j)
```

`Erdos634.BeesonSegWalk.interior_segment_walk` in `lean/Erdos634/Draft/BeesonSegWalkC.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hf : f ≠ 0
  hXY : X ≠ Y
  hS : segment ℝ X Y ⊆ {y | f y = c}
  hint : openSegment ℝ X Y ⊆ interior D.target.carrier
  hwall : ∀ y ∈ openSegment ℝ X Y, ∀ (i : Fin N), y ∉ interior (D.tile i).carrier
  hNS : ∀ e ∈ D.lineChain f c, ((D.tile e.1).edge e.2 ∩ segment ℝ X Y).Subsingleton ∨ (D.tile e.1).edge e.2 ⊆ segment ℝ X Y
conclusion:
  ∃ part ⊆ D.lineChain f c, (∀ e ∈ part, (D.tile e.1).edge e.2 ⊆ segment ℝ X Y) ∧ (∀ e₁ ∈ part, ∀ e₂ ∈ part, e₁ ≠ e₂ → ((D.tile e₁.1).edge e₁.2 ∩ (D.tile e₂.1).edge e₂.2).Subsingleton) ∧ ∑ e ∈ part, dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = dist X Y ∧ ∀ e ∈ part, ∀ (Z : Erdos634.Geometry.Plane), Z = (D.tile e.1).pts e.2 ∨ Z = (D.tile e.1).pts (e.2 + 1) → Z ≠ X → Z ≠ Y → ∃ e' ∈ part, e' ≠ e ∧ (Z = (D.tile e'.1).pts e'.2 ∨ Z = (D.tile e'.1).pts (e'.2 + 1))
```
