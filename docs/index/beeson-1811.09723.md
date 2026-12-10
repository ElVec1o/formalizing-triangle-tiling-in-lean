# M. Beeson, arXiv:1811.09723 (version 5)

[Back to the index](../INDEX.md). How to check a row: [CHECKING.md](../CHECKING.md). All reads are internal; no outside check.

| Item | Status | Statement read | Lean declarations | Axioms | Witness | Pending (not yet approved) | Remarks |
|---|---|---|---|---|---|---|---|
| Lemma 12<br><sub>number of join tiles</sub> | PARTIAL | none recorded (the record marks it unaudited) | `Erdos634.Draft.BeesonOther1811L12Corr.lemma12_corrected_count`<br>`Erdos634.Draft.BeesonOther1811L12Corr.lemma12_count_eq_three_iff`<br>`Erdos634.Draft.BeesonOther1811L12Corr.joinCount_1440_range`<br>`Erdos634.Draft.BeesonOther1811L12Edge.edge_tiles_card_le_two`<br>`Erdos634.Draft.BeesonOther1811L12Edge.lemma12_corrected_count_dissection` | all standard | none recorded |  |  |
| Lemma 13<br><sub>a counting bound</sub> | PRINT-FALSE-REPAIRED | none recorded (the record marks it unaudited) | `Erdos634.Draft.BeesonOther1811L12Corr.lemma13_general` | all standard | `Erdos634.Draft.BeesonOther1811L12Corr.lemma13_witness_sharp` |  |  |

## Details

Given for theorems, for every entry with a restriction, and for entries with notes. "Hypotheses" are the binders of proposition type exactly as Lean prints them (white space collapsed). Data binders (the tiling, angles, numbers) are not repeated. A short list can hide strong assumptions inside a structure or a definition: read those definitions too.

### Lemma 12 (number of join tiles)

* Entry `1811.L12`. Status: PARTIAL. Statement read: none recorded (the record marks it unaudited).
* Assumptions and limits: Partial and reading-dependent: counting bounds from stated incidence hypotheses. Records: no refutation of the printed lemma is claimed.
* Witness: none recorded

`Erdos634.Draft.BeesonOther1811L12Corr.lemma12_corrected_count` in `lean/Erdos634/Draft/BeesonOther1811L12Corr.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hcJ : ∀ (i : Fin 3), c i ∈ J
  hcinj : Function.Injective c
  hce : ∀ (i : Fin 3), e (c i) = i
  hfib : ∀ (i : Fin 3), {x ∈ J | e x = i}.card ≤ 2
conclusion:
  3 ≤ J.card ∧ J.card ≤ 6
```

`Erdos634.Draft.BeesonOther1811L12Corr.lemma12_count_eq_three_iff` in `lean/Erdos634/Draft/BeesonOther1811L12Corr.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hcJ : ∀ (i : Fin 3), c i ∈ J
  hcinj : Function.Injective c
conclusion:
  J.card = 3 ↔ J = Finset.image c Finset.univ
```

`Erdos634.Draft.BeesonOther1811L12Corr.joinCount_1440_range` in `lean/Erdos634/Draft/BeesonOther1811L12Corr.lean` (theorem; axioms: none)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  3 ≤ Erdos634.Draft.BeesonOther1811D.joinCount Erdos634.Draft.G3CEqui60n1440.cert ∧ Erdos634.Draft.BeesonOther1811D.joinCount Erdos634.Draft.G3CEqui60n1440.cert ≤ 6 ∧ Erdos634.Draft.BeesonOther1811D.joinCount Erdos634.Draft.G3CEqui60n1440.cert ≠ 3
```

`Erdos634.Draft.BeesonOther1811L12Edge.edge_tiles_card_le_two` in `lean/Erdos634/Draft/BeesonOther1811L12Edge.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hpq : p ≠ q
conclusion:
  {i | Erdos634.Draft.BeesonOther1811L12Edge.HasEdge (D.tile i) p q}.card ≤ 2
```

`Erdos634.Draft.BeesonOther1811L12Edge.lemma12_corrected_count_dissection` in `lean/Erdos634/Draft/BeesonOther1811L12Edge.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hne : ∀ (i : Fin 3), edgeP i ≠ edgeQ i
  hJ : ∀ x ∈ J, Erdos634.Draft.BeesonOther1811L12Edge.HasEdge (D.tile x) (edgeP (e x)) (edgeQ (e x))
  hcJ : ∀ (i : Fin 3), c i ∈ J
  hcinj : Function.Injective c
  hce : ∀ (i : Fin 3), e (c i) = i
conclusion:
  3 ≤ J.card ∧ J.card ≤ 6
```

### Lemma 13 (a counting bound)

* Entry `1811.L13`. Status: PRINT-FALSE-REPAIRED. Statement read: none recorded (the record marks it unaudited).
* Assumptions and limits: The printed bound does not follow from the stated counting argument; lemma13_general is the corrected counting statement under explicit hypotheses, and lemma13_witness_sharp shows its constant is attained.
* Witness: `Erdos634.Draft.BeesonOther1811L12Corr.lemma13_witness_sharp`

`Erdos634.Draft.BeesonOther1811L12Corr.lemma13_general` in `lean/Erdos634/Draft/BeesonOther1811L12Corr.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hS : ∀ (i : Fin 3), S i ⊆ T
  hk : ∀ (i : Fin 3), 2 * k - 1 ≤ (S i).card
  hO : ∀ (x : τ) (i j : Fin 3), i ≠ j → x ∈ S i → x ∈ S j → x ∈ O
  hO6 : O.card ≤ 6
  hno3 : ∀ (x : τ), ¬(x ∈ S 0 ∧ x ∈ S 1 ∧ x ∈ S 2)
  hk1 : 1 ≤ k
conclusion:
  6 * k ≤ T.card + 9
```
