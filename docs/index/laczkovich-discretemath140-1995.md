# M. Laczkovich, Discrete Math. 140 (1995)

[Back to the index](../INDEX.md). How to check a row: [CHECKING.md](../CHECKING.md). All reads are internal; no outside check.

| Item | Status | Statement read | Lean declarations | Axioms | Witness | Pending (not yet approved) | Remarks |
|---|---|---|---|---|---|---|---|
| Lemma 2.1 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.LaczL21.lemma21` | all standard | `Erdos634.LaczL21.lemma21_nat_witness` |  |  |
| Theorem 2.3 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Laczkovich9u.thm23_printed` | all standard | `Erdos634.Laczkovich9u.wit_thm23_first` |  |  |
| Theorem 2.4 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.LaczL35.thm24_printed`<br>`Erdos634.LaczL28.thm24_all_triples` | all standard | `Erdos634.LaczL36.wit24_printed` |  |  |
| Theorem 2.5 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.LaczL35.thm25_printed` | all standard | `Erdos634.LaczL36.wit25_printed` |  |  |
| Lemma 3.2 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Laczkovich9.lemma32_dm140` | all standard | `Erdos634.Laczkovich9.lemma32_dm140_witness` |  |  |
| Theorem 3.3 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Laczkovich9.dm140_thm33` | all standard | none recorded |  |  |
| Theorem 3.4 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Laczkovich9.dm140_thm34` | all standard | `Erdos634.Laczkovich9.thm34_witness` |  |  |
| Theorem 4.1<br><sub>tiling a triangle by similar triangles</sub> | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.LaczFormal4.thm41_sim` | all standard | none recorded |  |  |
| Theorem 4.2 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.LaczFormal.T42A.thm42` | all standard | none recorded |  |  |
| Theorem 5.1<br><sub>classification for triangle targets</sub> | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.LaczFormal.T51p.thm51_similar_printed` | all standard | `Erdos634.Draft.LaczFormal.T51p.witness_printed` |  |  |
| Theorem 5.3<br><sub>classification, congruent tiles</sub> | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.LaczFormal.T51i15.thm53_full` | all standard | `Erdos634.Draft.LaczFormal.T51i15.witness_thm51_thm53` |  |  |
| Theorem 5.4 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.LaczFormal.T51i5.thm54_similar` | all standard | none recorded |  |  |
| Lemma 5.2 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.LaczFormal.lacz_lemma_5_2` | all standard | `Erdos634.Draft.LaczFormal.lacz_lemma_5_2_witness` |  |  |
| Theorem 3.1 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.Wk24DMThm31Print.thm31_print` | all standard | `Erdos634.Laczkovich9.thm31_witness_357` |  |  |
| Lemma 2.2 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.LaczWrapLem22.lemma22_printed` | all standard | `Erdos634.L95C.l95c_lemma22_i_instance`<br>`Erdos634.Draft.LaczWrapLem22.lemma22_witness_ii`<br>`Erdos634.Draft.LaczWrapLem22.lemma22_witness_iii` |  | names follow the later record |
| Theorem 2.6 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.Wk74.thm26_shapes`<br>`Erdos634.Draft.Wk74.thm26_every_admissible` | all standard | none recorded |  | names follow the later record |
| Intro-a | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.Wk74.dm_intro` | all standard | none recorded |  |  |
| Intro-b | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.Wk74.dm_intro`<br>`Erdos634.Draft.Wk22EquiInf.equilateral_c_infinite` (not checked) | 1 of 2 checked | `Erdos634.Draft.Wk22EquiInf.equilateral_c_infinite_witness` (not checked) |  | names follow the later record |

## Details

Given for theorems, for every entry with a restriction, and for entries with notes. "Hypotheses" are the binders of proposition type exactly as Lean prints them (white space collapsed). Data binders (the tiling, angles, numbers) are not repeated. A short list can hide strong assumptions inside a structure or a definition: read those definitions too.

### Theorem 2.3

* Entry `DM-Thm2.3`. Status: DONE; VERIFIED (internal). Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: `Erdos634.Laczkovich9u.wit_thm23_first`

`Erdos634.Laczkovich9u.thm23_printed` in `lean/Erdos634/Draft/LaczFormal9u.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  h0 : 0 < α
  h1 : α < Real.pi / 3
  hq : ∃ q, Real.cos α = ↑q
  hT : Erdos634.LaczL35.HasAngles T α α (Real.pi - 2 * α)
conclusion:
  Erdos634.LaczL35.PrintedConcl T α (2 * α) (Real.pi - 3 * α)
definition:
  Erdos634.LaczL35.PrintedConcl := fun T α β γ => ∃ Δ', Erdos634.LaczL35.vang Δ' 0 = α ∧ Erdos634.LaczL35.vang Δ' 1 = β ∧ Erdos634.LaczL35.vang Δ' 2 = γ ∧ ∃ M D, D.target.carrier = T.carrier ∧ D.model.Congruent Δ'
```

### Theorem 2.4

* Entry `DM-Thm2.4`. Status: DONE; VERIFIED (internal). Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: `Erdos634.LaczL36.wit24_printed`

`Erdos634.LaczL35.thm24_printed` in `lean/Erdos634/Draft/LaczFormalL35Print.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  h0 : 0 < α
  h1 : α < Real.pi / 3
  hq : ∃ q, Real.sin (α / 2) = ↑q
  hβ : β = (Real.pi - 3 * α) / 2
  hγ : γ = (Real.pi + α) / 2
  hT : Erdos634.LaczL35.HasAngles T α α (Real.pi - 2 * α) ∨ Erdos634.LaczL35.HasAngles T α (α + β) (α + β) ∨ Erdos634.LaczL35.HasAngles T β β (3 * α) ∨ Erdos634.LaczL35.HasAngles T α (2 * α) (2 * β) ∨ Erdos634.LaczL35.HasAngles T β (2 * α) (α + β)
conclusion:
  Erdos634.LaczL35.PrintedConcl T α β γ
definition:
  Erdos634.LaczL35.PrintedConcl := fun T α β γ => ∃ Δ', Erdos634.LaczL35.vang Δ' 0 = α ∧ Erdos634.LaczL35.vang Δ' 1 = β ∧ Erdos634.LaczL35.vang Δ' 2 = γ ∧ ∃ M D, D.target.carrier = T.carrier ∧ D.model.Congruent Δ'
```

`Erdos634.LaczL28.thm24_all_triples` in `lean/Erdos634/Draft/LaczFormalL28All.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  ha0 : 0 < a0
  ha1 : a0 < 1
  hA : R.a = a0 * R.c
  hB : R.b = (1 - a0 ^ 2) * R.c
conclusion:
  (∀ (T' : Erdos634.Geometry.Tri), dist (T'.pts 1) (T'.pts 0) = dist (T'.pts 1) (T'.pts 2) → Erdos634.Geometry.cornerAngle (T'.pts 1) (T'.pts 0) (T'.pts 2) = Erdos634.Geometry.cornerAngle (R.Δ.pts 1) (R.Δ.pts 0) (R.Δ.pts 2) → Erdos634.LaczL28.Dissectable R T') ∧ (∀ (T' : Erdos634.Geometry.Tri), dist (T'.pts 2) (T'.pts 0) = dist (T'.pts 2) (T'.pts 1) → Erdos634.Geometry.cornerAngle (T'.pts 0) (T'.pts 2) (T'.pts 1) = Erdos634.Geometry.cornerAngle (R.Δ.pts 1) (R.Δ.pts 0) (R.Δ.pts 2) → Erdos634.LaczL28.Dissectable R T') ∧ (∀ (T' : Erdos634.Geometry.Tri), EuclideanGeometry.angle (T'.pts 0) (T'.pts 1) (T'.pts 2) = EuclideanGeometry.angle (R.Δ.pts 0) (R.Δ.pts 1) (R.Δ.pts 2) → EuclideanGeometry.angle (T'.pts 1) (T'.pts 2) (T'.pts 0) = EuclideanGeometry.angle (R.Δ.pts 0) (R.Δ.pts 1) (R.Δ.pts 2) → Erdos634.LaczL28.Dissectable R T') ∧ (∀ (T' : Erdos634.Geometry.Tri), EuclideanGeometry.angle (T'.pts 0) (T'.pts 1) (T'.pts 2) = EuclideanGeometry.angle (R.Δ.pts 1) (R.Δ.pts 0) (R.Δ.pts 2) + EuclideanGeometry.angle (R.Δ.pts 1) (R.Δ.pts 0) (R.Δ.pts 2) → EuclideanGeometry.angle (T'.pts 1) (T'.pts 2) (T'.pts 0) = EuclideanGeometry.angle (R.Δ.pts 1) (R.Δ.pts 0) (R.Δ.pts 2) → Erdos634.LaczL28.Dissectable R T') ∧ ∀ (T' : Erdos634.Geometry.Tri), EuclideanGeometry.angle (T'.pts 0) (T'.pts 1) (T'.pts 2) = EuclideanGeometry.angle (R.Δ.pts 0) (R.Δ.pts 1) (R.Δ.pts 2) → EuclideanGeometry.angle (T'.pts 1) (T'.pts 2) (T'.pts 0) = EuclideanGeometry.angle (R.Δ.pts 1) (R.Δ.pts 0) (R.Δ.pts 2) + EuclideanGeometry.angle (R.Δ.pts 0) (R.Δ.pts 1) (R.Δ.pts 2) → Erdos634.LaczL28.Dissectable R T'
```

### Theorem 2.5

* Entry `DM-Thm2.5`. Status: DONE; VERIFIED (internal). Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: `Erdos634.LaczL36.wit25_printed`

`Erdos634.LaczL35.thm25_printed` in `lean/Erdos634/Draft/LaczFormalL35Print.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  h0 : 0 < α
  h1 : α < Real.pi / 3
  hu : ∃ u, √3 * Real.sin α = ↑u
  hv : ∃ v, Real.cos α = ↑v
  hβ : β = Real.pi / 3 - α
  hγ : γ = 2 * Real.pi / 3
  hT : Erdos634.LaczL35.HasAngles T α α (Real.pi - 2 * α) ∨ Erdos634.LaczL35.HasAngles T α (2 * α) (Real.pi - 3 * α) ∨ Erdos634.LaczL35.HasAngles T α (2 * β) (2 * α + β) ∨ Erdos634.LaczL35.HasAngles T α (α + β) (α + 2 * β) ∨ Erdos634.LaczL35.HasAngles T (2 * α) (2 * β) (α + β) ∨ Erdos634.LaczL35.HasAngles T (α + β) (α + β) (α + β)
conclusion:
  Erdos634.LaczL35.PrintedConcl T α β γ
definition:
  Erdos634.LaczL35.PrintedConcl := fun T α β γ => ∃ Δ', Erdos634.LaczL35.vang Δ' 0 = α ∧ Erdos634.LaczL35.vang Δ' 1 = β ∧ Erdos634.LaczL35.vang Δ' 2 = γ ∧ ∃ M D, D.target.carrier = T.carrier ∧ D.model.Congruent Δ'
```

### Theorem 3.3

* Entry `DM-Thm3.3`. Status: DONE; VERIFIED (internal). Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: none recorded
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Laczkovich9.dm140_thm33` in `lean/Erdos634/Draft/LaczFormal9c.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hx : x ≠ 0
  hy : y ≠ 0
  h1 : x + 2 * y ≠ 0
  h2 : y + 2 * x ≠ 0
conclusion:
  ∃ k N, 0 < k ∧ N = (x * y * (x + 2 * y) * (y + 2 * x)).natAbs * k ^ 2 ∧ ∃ D, Erdos634.Draft.TheoremPConditional.Equilateral D ∧ ∃ s, 0 < s ∧ ∃ σ, D.model.oppLen (σ 0) = s * ↑(x * (x + 2 * y)).natAbs ∧ D.model.oppLen (σ 1) = s * ↑(y * (y + 2 * x)).natAbs ∧ D.model.oppLen (σ 2) = s * ↑(x ^ 2 + x * y + y ^ 2).natAbs
```

### Theorem 3.4

* Entry `DM-Thm3.4`. Status: DONE; VERIFIED (internal). Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: `Erdos634.Laczkovich9.thm34_witness`
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Laczkovich9.dm140_thm34` in `lean/Erdos634/Draft/LaczFormal9d.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hS : ∀ p ∈ S, Nat.Prime p
conclusion:
  ∃ N D, Erdos634.Draft.TheoremPConditional.Equilateral D ∧ ∀ p ∈ S, Odd (padicValNat p N)
```

### Theorem 4.1 (tiling a triangle by similar triangles)

* Entry `DM-Thm4.1`. Status: DONE; VERIFIED (internal). Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: none recorded
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.LaczFormal4.thm41_sim` in `lean/Erdos634/Draft/LaczFormal4e.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hreg : D.region = T.carrier
  hnot : ¬∀ (l : Fin 3), ∃ q, D.model.angleAt l = ↑q * Real.pi
conclusion:
  ∃ σ ρ, Erdos634.Draft.LaczFormal4.Out (D.model.angleAt (σ 0)) (D.model.angleAt (σ 1)) (D.model.angleAt (σ 2)) (T.angleAt (ρ 0)) (T.angleAt (ρ 1)) (T.angleAt (ρ 2))
```

### Theorem 4.2

* Entry `DM-Thm4.2`. Status: DONE; VERIFIED (internal). Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: none recorded
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.LaczFormal.T42A.thm42` in `lean/Erdos634/Draft/LaczFormalDM140Thm42D4.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hT : ¬∀ (k : Fin 3), ∃ q, T.angleAt k = ↑q * Real.pi
conclusion:
  (Erdos634.Draft.LaczFormal.T51i14.sSet T).Finite ∧ Erdos634.Draft.LaczFormal.T51i14.sT T ≤ 6
```

### Theorem 5.1 (classification for triangle targets)

* Entry `DM-Thm5.1`. Status: DONE; VERIFIED (internal). Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: `Erdos634.Draft.LaczFormal.T51p.witness_printed`
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.LaczFormal.T51p.thm51_similar_printed` in `lean/Erdos634/Draft/LaczFormalDM140T51p0.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hreg : D.region = T.carrier
  hrat : ∀ (l : Fin 3), ∃ q, D.model.angleAt l = ↑q * Real.pi
conclusion:
  ∃ σ ρ, Erdos634.Draft.LaczFormal.T51p.Out51p (D.model.angleAt (σ 0)) (D.model.angleAt (σ 1)) (D.model.angleAt (σ 2)) (T.angleAt (ρ 0)) (T.angleAt (ρ 1)) (T.angleAt (ρ 2))
```

### Theorem 5.3 (classification, congruent tiles)

* Entry `DM-Thm5.3`. Status: DONE; VERIFIED (internal). Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: `Erdos634.Draft.LaczFormal.T51i15.witness_thm51_thm53`
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.LaczFormal.T51i15.thm53_full` in `lean/Erdos634/Draft/LaczFormalDM140T51i15.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hcomm : Erdos634.Draft.LaczFormal.CommAngles T
  hne : ∃ k, T.angleAt k ≠ Real.pi / 3
conclusion:
  (Erdos634.Draft.LaczFormal.T51i14.sSet T).Finite ∧ Erdos634.Draft.LaczFormal.T51i14.sT T ≤ 4 ∧ (Erdos634.Laczkovich9.cSet T).Finite ∧ Erdos634.Laczkovich9.cT T ≤ 2 ∧ ((∀ (i j : Fin 3), i ≠ j → T.angleAt i ≠ T.angleAt j) → Erdos634.Laczkovich9.cT T = 1) ∧ ((∃ τ, T.angleAt (τ 0) = Real.pi / 4 ∧ T.angleAt (τ 1) = Real.pi / 4 ∧ T.angleAt (τ 2) = Real.pi / 2) → Erdos634.Laczkovich9.cT T = 1) ∧ (dist (T.pts 2) (T.pts 0) = dist (T.pts 2) (T.pts 1) → T.angleAt 0 ≠ Real.pi / 4 → T.angleAt 0 ≠ Real.pi / 3 → Erdos634.Laczkovich9.cT T = 2)
```

### Theorem 5.4

* Entry `DM-Thm5.4`. Status: DONE; VERIFIED (internal). Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: none recorded
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.LaczFormal.T51i5.thm54_similar` in `lean/Erdos634/Draft/LaczFormalDM140T51i5.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hreg : D.region = T.carrier
  hT : ∀ (k : Fin 3), T.angleAt k = Real.pi / 3
conclusion:
  ∃ l, D.model.angleAt l = Real.pi / 3 ∨ D.model.angleAt l = 2 * Real.pi / 3
```

### Theorem 3.1

* Entry `DM-Thm3.1`. Status: DONE; VERIFIED (internal). Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: `Erdos634.Laczkovich9.thm31_witness_357`
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.Wk24DMThm31Print.thm31_print` in `lean/Erdos634/Draft/Wk24DMThm31Print.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hβ : Erdos634.LaczL35.vang R.Δ 1 = Real.pi / 3 ∨ Erdos634.LaczL35.vang R.Δ 1 = 2 * Real.pi / 3
conclusion:
  ∃ N D, Erdos634.Draft.TheoremPConditional.Equilateral D ∧ ∃ r, ∃ (hr : 0 < r), D.model.Congruent (Erdos634.Realizable.scaleTri r ⋯ R.Δ)
```

### Theorem 2.6

* Entry `DM-Thm2.6`. Status: DONE; VERIFIED (internal). Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: none recorded
* Names: The project's status table lists other (different, weaker or abbreviated) declarations for this entry; the names given here are those of the later record.
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.Wk74.thm26_shapes` in `lean/Erdos634/Draft/Wk74D.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  {m | ∃ T, Erdos634.Laczkovich9.shape T = m ∧ Erdos634.Draft.Wk74.IsIsosceles T ∧ 6 ≤ (Erdos634.Laczkovich9.cSet T).encard}.Infinite
```

`Erdos634.Draft.Wk74.thm26_every_admissible` in `lean/Erdos634/Draft/Wk74A.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  h : Erdos634.Draft.Wk74.Adm r
conclusion:
  0 < Erdos634.Laczkovich9x.alphaOf r ∧ Erdos634.Laczkovich9x.alphaOf r < Real.pi / 3 ∧ Real.sin (Erdos634.Laczkovich9x.alphaOf r / 6) = ↑(Erdos634.Laczkovich9x.sQ r) ∧ √3 * Real.cos (Erdos634.Laczkovich9x.alphaOf r / 6) = ↑(Erdos634.Laczkovich9x.uQ r) ∧ (¬∃ q, Erdos634.Laczkovich9x.alphaOf r = ↑q * Real.pi) ∧ (∃ T, Erdos634.LaczL35.HasAngles T (Erdos634.Laczkovich9x.alphaOf r) (Erdos634.Laczkovich9x.alphaOf r) (Real.pi - 2 * Erdos634.Laczkovich9x.alphaOf r)) ∧ ∀ (T : Erdos634.Geometry.Tri), Erdos634.LaczL35.HasAngles T (Erdos634.Laczkovich9x.alphaOf r) (Erdos634.Laczkovich9x.alphaOf r) (Real.pi - 2 * Erdos634.Laczkovich9x.alphaOf r) → Erdos634.Laczkovich9w.SixShapes T ∧ 6 ≤ (Erdos634.Laczkovich9.cSet T).encard ∧ (Erdos634.Laczkovich9.cSet T).Finite ∧ Erdos634.Laczkovich9.cT T = 6
```
