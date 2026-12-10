# M. Laczkovich, Discrete Comput. Geom. 19 (1998)

[Back to the index](../INDEX.md). How to check a row: [CHECKING.md](../CHECKING.md). All reads are internal; no outside check.

| Item | Status | Statement read | Lean declarations | Axioms | Witness | Pending (not yet approved) | Remarks |
|---|---|---|---|---|---|---|---|
| Lemma 10 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.LaczFormal32.lemma10_min` | all standard | `Erdos634.Draft.LaczFormal32.witness_good` |  |  |
| Lemma 6 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.Wk38.lemma6` | all standard | none recorded |  |  |
| Lemma 7 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.Wk52.lemma7_both` | all standard | none recorded |  |  |
| Lemma 8 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.Wk53.lemma8_print`<br>`Erdos634.Draft.Wk53.lemma8_cw` | all standard | none recorded |  |  |
| Proposition 1 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.Wk79.prop1_printed` | all standard | none recorded |  | names follow the later record |
| Theorem 2<br><sub>regular polygons tiled by similar triangles</sub> | PARTIAL | internal read of part of the entry | `Erdos634.Draft.Wk56.thm2_n3`<br>`Erdos634.Draft.Wk56.thm2_n4`<br>`Erdos634.Draft.Wk56.thm2_n6`<br>`Erdos634.Draft.Wk56.thm2_n8`<br>`Erdos634.Draft.Wk57E.thm2_n5`<br>`Erdos634.Draft.Wk72.thm2_n7`<br>`Erdos634.Draft.Wk73.thm2_n9`<br>`Erdos634.Draft.Wk73.thm2_n10`<br>`Erdos634.Draft.Wk73.thm2_n11`<br>`Erdos634.Draft.Wk73.thm2_n12`<br>`Erdos634.Draft.Wk104.thm2_n8_24`<br>`Erdos634.Draft.Wk104.thm2_upto18`<br>`Erdos634.Draft.Audit104.thm2_s_upto18`<br>`Erdos634.Draft.Wk79.thm2_s_of` | all standard | none recorded |  |  |
| Theorem 3<br><sub>angle triples for polygons</sub> | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.Wk87.thm3_printed` | all standard | Limited: Records: witnesses for some branches only. |  | names follow the later record |
| Theorem 4<br><sub>finiteness of irregular angle triples</sub> | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.LaczFormal4E.thm4_true_vertices` | all standard | none recorded |  | names follow the later record |
| Corollary 5 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.Wk87.cor5_printed`<br>`Erdos634.Draft.Wk87.cor5_printed_bound` | all standard | Limited: Partial: one branch of the bound has no example. |  | names follow the later record |
| Lemma 9 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.LaczWrapL9.lemma9_exact_i` | all standard | `Erdos634.Draft.LaczWrapL9.lemma9_exact_witness` |  | names follow the later record |
| Lemma 11 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.LaczFormal4.lemma11` | all standard | none recorded |  |  |
| Lemma 12<br><sub>a denominator bound (large-N case)</sub> | PARTIAL | internal read recorded (it notes possible vacuity) | `Erdos634.Draft.LaczFormal4.DCG19L1013.lemma12_print` | all standard | Possibly vacuous: No instance and no proof that none exists (large-N hypotheses); possibly vacuous. | Partial witness: every hypothesis except the size bound N > 8n+16 (instance with N = 13, n = 2). Not decided. |  |
| Lemma 13<br><sub>a second denominator bound (large-N case)</sub> | PARTIAL | internal read recorded (it notes possible vacuity) | `Erdos634.Draft.LaczFormal4.DCG19L1013.lemma13_print` | all standard | Possibly vacuous: No instance and no proof that none exists (large-N hypotheses); possibly vacuous. | Partial witness: every hypothesis except the size bound N > 120n (same instance). Not decided. |  |

## Details

Given for theorems, for every entry with a restriction, and for entries with notes. "Hypotheses" are the binders of proposition type exactly as Lean prints them (white space collapsed). Data binders (the tiling, angles, numbers) are not repeated. A short list can hide strong assumptions inside a structure or a definition: read those definitions too.

### Theorem 2 (regular polygons tiled by similar triangles)

* Entry `DCG19-Thm2`. Status: PARTIAL. Statement read: internal read of part of the entry.
* Assumptions and limits: Partial: the status column covers a range of n only. Each listed theorem proves the statement Thm2Stmt for one n. For n of 19 or more the construction used here was not reproduced; nothing is claimed against the paper.
* Witness: none recorded
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.Wk56.thm2_n3` in `lean/Erdos634/Draft/Wk56E.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  Erdos634.Draft.Wk56.Thm2Stmt 3
definition:
  Erdos634.Draft.Wk56.Thm2Stmt := fun n => ∀ (ρ : ℝ), 0 < ρ → Erdos634.Draft.Wk56.SimTrapDec (Erdos634.Draft.Wk56.regPoly n ρ)
```

`Erdos634.Draft.Wk56.thm2_n4` in `lean/Erdos634/Draft/Wk56B.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  Erdos634.Draft.Wk56.Thm2Stmt 4
definition:
  Erdos634.Draft.Wk56.Thm2Stmt := fun n => ∀ (ρ : ℝ), 0 < ρ → Erdos634.Draft.Wk56.SimTrapDec (Erdos634.Draft.Wk56.regPoly n ρ)
```

`Erdos634.Draft.Wk56.thm2_n6` in `lean/Erdos634/Draft/Wk56C.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  Erdos634.Draft.Wk56.Thm2Stmt 6
definition:
  Erdos634.Draft.Wk56.Thm2Stmt := fun n => ∀ (ρ : ℝ), 0 < ρ → Erdos634.Draft.Wk56.SimTrapDec (Erdos634.Draft.Wk56.regPoly n ρ)
```

`Erdos634.Draft.Wk56.thm2_n8` in `lean/Erdos634/Draft/Wk56N.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  Erdos634.Draft.Wk56.Thm2Stmt 8
definition:
  Erdos634.Draft.Wk56.Thm2Stmt := fun n => ∀ (ρ : ℝ), 0 < ρ → Erdos634.Draft.Wk56.SimTrapDec (Erdos634.Draft.Wk56.regPoly n ρ)
```

`Erdos634.Draft.Wk57E.thm2_n5` in `lean/Erdos634/Draft/Wk57E.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  Erdos634.Draft.Wk56.Thm2Stmt 5
definition:
  Erdos634.Draft.Wk56.Thm2Stmt := fun n => ∀ (ρ : ℝ), 0 < ρ → Erdos634.Draft.Wk56.SimTrapDec (Erdos634.Draft.Wk56.regPoly n ρ)
```

`Erdos634.Draft.Wk72.thm2_n7` in `lean/Erdos634/Draft/Wk72U.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  Erdos634.Draft.Wk56.Thm2Stmt 7
definition:
  Erdos634.Draft.Wk56.Thm2Stmt := fun n => ∀ (ρ : ℝ), 0 < ρ → Erdos634.Draft.Wk56.SimTrapDec (Erdos634.Draft.Wk56.regPoly n ρ)
```

`Erdos634.Draft.Wk73.thm2_n9` in `lean/Erdos634/Draft/Wk73U9.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  Erdos634.Draft.Wk56.Thm2Stmt 9
definition:
  Erdos634.Draft.Wk56.Thm2Stmt := fun n => ∀ (ρ : ℝ), 0 < ρ → Erdos634.Draft.Wk56.SimTrapDec (Erdos634.Draft.Wk56.regPoly n ρ)
```

`Erdos634.Draft.Wk73.thm2_n10` in `lean/Erdos634/Draft/Wk73U10.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  Erdos634.Draft.Wk56.Thm2Stmt 10
definition:
  Erdos634.Draft.Wk56.Thm2Stmt := fun n => ∀ (ρ : ℝ), 0 < ρ → Erdos634.Draft.Wk56.SimTrapDec (Erdos634.Draft.Wk56.regPoly n ρ)
```

`Erdos634.Draft.Wk73.thm2_n11` in `lean/Erdos634/Draft/Wk73U11.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  Erdos634.Draft.Wk56.Thm2Stmt 11
definition:
  Erdos634.Draft.Wk56.Thm2Stmt := fun n => ∀ (ρ : ℝ), 0 < ρ → Erdos634.Draft.Wk56.SimTrapDec (Erdos634.Draft.Wk56.regPoly n ρ)
```

`Erdos634.Draft.Wk73.thm2_n12` in `lean/Erdos634/Draft/Wk73U12.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  Erdos634.Draft.Wk56.Thm2Stmt 12
definition:
  Erdos634.Draft.Wk56.Thm2Stmt := fun n => ∀ (ρ : ℝ), 0 < ρ → Erdos634.Draft.Wk56.SimTrapDec (Erdos634.Draft.Wk56.regPoly n ρ)
```

`Erdos634.Draft.Wk104.thm2_n8_24` in `lean/Erdos634/Draft/Wk104I.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  a : 0 < ρ
conclusion:
  Erdos634.Draft.Wk104.DecExactly (Erdos634.Draft.Wk56.regPoly 8 ρ) 24
definition:
  Erdos634.Draft.Wk104.DecExactly := fun S N => ∃ c b h F, 0 < h ∧ 0 < b ∧ 0 < b - 2 * h * c ∧ F.card = N ∧ (∀ T ∈ F, Erdos634.Draft.Wk56.SimTrap c b h T ∧ (interior T).Nonempty) ∧ ⋃₀ ↑F = S ∧ ∀ T ∈ F, ∀ T' ∈ F, T ≠ T' → Disjoint (interior T) (interior T')
```

`Erdos634.Draft.Wk104.thm2_upto18` in `lean/Erdos634/Draft/Wk104J.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  h1 : 3 ≤ n
  h2 : n ≤ 18
conclusion:
  Erdos634.Draft.Wk56.Thm2Stmt n
definition:
  Erdos634.Draft.Wk56.Thm2Stmt := fun n => ∀ (ρ : ℝ), 0 < ρ → Erdos634.Draft.Wk56.SimTrapDec (Erdos634.Draft.Wk56.regPoly n ρ)
```

`Erdos634.Draft.Audit104.thm2_s_upto18` in `lean/Erdos634/Draft/Audit104A.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  h1 : 3 ≤ n
  h2 : n ≤ 18
  hρ : 0 < ρ
conclusion:
  Cardinal.mk ↑(Erdos634.Draft.Wk66.sA (Erdos634.Draft.Wk56.regPoly n ρ)) = Cardinal.aleph0
```

`Erdos634.Draft.Wk79.thm2_s_of` in `lean/Erdos634/Draft/Wk79E.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hn : 3 ≤ n
  h : Erdos634.Draft.Wk56.Thm2Stmt n
  hρ : 0 < ρ
conclusion:
  Cardinal.mk ↑(Erdos634.Draft.Wk66.sA (Erdos634.Draft.Wk56.regPoly n ρ)) = Cardinal.aleph0
```

### Theorem 3 (angle triples for polygons)

* Entry `DCG19-Thm3`. Status: DONE; VERIFIED (internal). Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: Limited: Records: witnesses for some branches only.
* Names: The project's status table lists other (different, weaker or abbreviated) declarations for this entry; the names given here are those of the later record.
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.Wk87.thm3_printed` in `lean/Erdos634/Draft/Wk87A.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hinj : Function.Injective P.v
  hs1 : (Erdos634.Draft.Wk53.RegTriples (Erdos634.Draft.LaczFormal4E.loopRegion P)).Nonempty
conclusion:
  ∃ θ n, (0 < θ ∧ θ < Real.pi) ∧ Erdos634.Draft.Wk66.PolyListing (Erdos634.Draft.LaczFormal4E.loopRegion P) θ ∧ Erdos634.Draft.Wk38.TrapDec θ (Real.pi - θ) (Erdos634.Draft.LaczFormal4E.loopRegion P) n
```

### Theorem 4 (finiteness of irregular angle triples)

* Entry `DCG19-Thm4`. Status: DONE; VERIFIED (internal). Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: none recorded
* Names: The project's status table lists other (different, weaker or abbreviated) declarations for this entry; the names given here are those of the later record.
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.LaczFormal4E.thm4_true_vertices` in `lean/Erdos634/Draft/LaczDCG19T4N10.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hinj : Function.Injective P.v
conclusion:
  3 ≤ Erdos634.Draft.LaczFormal4E.nTrue P ∧ (Erdos634.Draft.LaczFormal4.TriplesR (Erdos634.Draft.LaczFormal4E.loopRegion P)).Finite ∧ (Erdos634.Draft.LaczFormal4.TriplesR (Erdos634.Draft.LaczFormal4E.loopRegion P)).ncard ≤ (144 * 121 ^ 4 + 2101 ^ 4) * Erdos634.Draft.LaczFormal4E.nTrue P ^ 6
```

### Lemma 12 (a denominator bound (large-N case))

* Entry `DCG19-Lem12`. Status: PARTIAL. Statement read: internal read recorded (it notes possible vacuity).
* Assumptions and limits: Assumes a minimal system with more than 8n+16 pieces and a pair of rows with a covering property; these large-N hypotheses have no instance.
* Witness: Possibly vacuous: No instance and no proof that none exists (large-N hypotheses); possibly vacuous.
* **Pending (not yet approved; does not change the status above):** Partial witness: every hypothesis except the size bound N > 8n+16 (instance with N = 13, n = 2). Not decided.

`Erdos634.Draft.LaczFormal4.DCG19L1013.lemma12_print` in `lean/Erdos634/Draft/LaczDCG19L1013B.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hv : ∀ (l : Fin 3), 0 < v l
  hs : v 0 + v 1 + v 2 = 1
  hcor : ∀ (i : Fin n), a i < 2
  hmin : S.IsMin
  hN : 8 * n + 16 < S.N
  htu : {t, u} ≤ S.rows
  h1 : ∀ (l : Fin 3), 0 < t.c l ∨ 0 < u.c l
conclusion:
  ∃ d, 0 < d ∧ d ≤ max (Erdos634.Draft.LaczFormal4.D3 t u).natAbs 50 ∧ Erdos634.Draft.LaczFormal4.TriDen v d
```

`Erdos634.Draft.Wk105C.lemma12_13_partial_witness` [pending] in `lean/Erdos634/Draft/Wk105C.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  (∀ (i : Fin 2), 0 < Erdos634.Draft.Wk105C.aW i ∧ Erdos634.Draft.Wk105C.aW i < 2 ∧ Erdos634.Draft.Wk105C.aW i ≠ 1) ∧ ∑ i, Erdos634.Draft.Wk105C.aW i < ↑2 ∧ (∀ (l : Fin 3), 0 < Erdos634.Draft.Wk105C.vW l) ∧ Erdos634.Draft.Wk105C.vW 0 + Erdos634.Draft.Wk105C.vW 1 + Erdos634.Draft.Wk105C.vW 2 = 1 ∧ ∃ S, S.IsMin ∧ S.toMSys.IsMin ∧ S.N = 13 ∧ {Erdos634.Draft.Wk105C.rT, Erdos634.Draft.Wk105C.rU} ≤ S.rows ∧ (∀ (l : Fin 3), 0 < Erdos634.Draft.Wk105C.rT.c l ∨ 0 < Erdos634.Draft.Wk105C.rU.c l) ∧ ¬8 * 2 + 16 < S.N ∧ ¬120 * 2 < S.N
```

### Lemma 13 (a second denominator bound (large-N case))

* Entry `DCG19-Lem13`. Status: PARTIAL. Statement read: internal read recorded (it notes possible vacuity).
* Assumptions and limits: Assumes a minimal system with more than 120n pieces; no instance is known.
* Witness: Possibly vacuous: No instance and no proof that none exists (large-N hypotheses); possibly vacuous.
* **Pending (not yet approved; does not change the status above):** Partial witness: every hypothesis except the size bound N > 120n (same instance). Not decided.

`Erdos634.Draft.LaczFormal4.DCG19L1013.lemma13_print` in `lean/Erdos634/Draft/LaczDCG19L1013B.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hv : ∀ (l : Fin 3), 0 < v l
  hs : v 0 + v 1 + v 2 = 1
  hcor : ∀ (i : Fin n), a i < 2
  hmin : S.IsMin
  hn : 0 < n
  hN : 120 * n < S.N
conclusion:
  ∃ d, 0 < d ∧ d ≤ 2100 ∧ Erdos634.Draft.LaczFormal4.Den (v l) d
```

`Erdos634.Draft.Wk105C.lemma12_13_partial_witness` [pending] in `lean/Erdos634/Draft/Wk105C.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  (∀ (i : Fin 2), 0 < Erdos634.Draft.Wk105C.aW i ∧ Erdos634.Draft.Wk105C.aW i < 2 ∧ Erdos634.Draft.Wk105C.aW i ≠ 1) ∧ ∑ i, Erdos634.Draft.Wk105C.aW i < ↑2 ∧ (∀ (l : Fin 3), 0 < Erdos634.Draft.Wk105C.vW l) ∧ Erdos634.Draft.Wk105C.vW 0 + Erdos634.Draft.Wk105C.vW 1 + Erdos634.Draft.Wk105C.vW 2 = 1 ∧ ∃ S, S.IsMin ∧ S.toMSys.IsMin ∧ S.N = 13 ∧ {Erdos634.Draft.Wk105C.rT, Erdos634.Draft.Wk105C.rU} ≤ S.rows ∧ (∀ (l : Fin 3), 0 < Erdos634.Draft.Wk105C.rT.c l ∨ 0 < Erdos634.Draft.Wk105C.rU.c l) ∧ ¬8 * 2 + 16 < S.N ∧ ¬120 * 2 < S.N
```
