# M. Laczkovich, Tilings of convex polygons with congruent triangles, Discrete Comput. Geom. 48 (2012)

[Back to the index](../INDEX.md). How to check a row: [CHECKING.md](../CHECKING.md). All reads are internal; no outside check.

| Item | Status | Statement read | Lean declarations | Axioms | Witness | Pending (not yet approved) | Remarks |
|---|---|---|---|---|---|---|---|
| Theorem 2.4<br><sub>consequences when two angle counts agree</sub> | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Laczkovich9.thm24_2012_csym` | all standard | `Erdos634.Laczkovich9.thm24_witness`<br>`Erdos634.Laczkovich9.csym_octagon`<br>Caution (automatic text check): no listed witness has a dissection or tiling structure in its type (checked in Lean, through three levels of project definitions), although a listed theorem is about tilings. Such a declaration may state only a conclusion, an instance of part of the hypotheses, or hide the tiling inside a definition: read it and its proof before treating it as a witness. |  |  |
| Theorem 3.4(ii)<br><sub>regular polygons: the angles of a regular tiling</sub> | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Laczkovich9.thm34ii_2012` | all standard | `Erdos634.Laczkovich9.thm34ii_witness` |  |  |
| Lemma 3.2 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.LaczFormal.RG.lemma32_tiling` | all standard | `Erdos634.Draft.LaczFormal.RG.witness_lemma32_tri`<br>`Erdos634.Draft.LaczFormal.lemma32_alg_witness` |  |  |
| Theorem 3.3<br><sub>tiles of the equilateral triangle</sub> | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.LaczThm33If.thm33_iff` | all standard | `Erdos634.Draft.LaczFormal.RG.sincomm_irr_family_wit_1215`<br>`Erdos634.Draft.LaczFormal.RG.thm33_only_if_wit` |  |  |
| Lemma 3.8<br><sub>rectangle tiled by right triangles</sub> | DONE<br>VERIFIED (unordered reading only) (internal) | internal read recorded | `Erdos634.Laczkovich.L2B7F.lemma38` | all standard | `Erdos634.Laczkovich.L2B7G.lemma38_witness` (not checked)<br>`Erdos634.Laczkovich.L2B7G.lemma38_witness_square` (not checked)<br>`Erdos634.Laczkovich.Hyg2.lemma38_irregular_witness` (not checked)<br>Limited: The witnesses lemma38_witness, lemma38_witness_square and lemma38_irregular_witness apply the theorem to region dissections; they need a Lean type check for this release. core345 is an arithmetic sub-lemma, not a witness. |  |  |
| Lemma 3.9 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Laczkovich.L1990Z3.lem39_no_rectangle` | all standard | none recorded |  |  |
| Corollary 3.7 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Laczkovich.L3xxB.cor37_iff` | all standard | `Erdos634.Laczkovich.L3xxB.witness_cor37_iff`<br>`Erdos634.Laczkovich.L3xxA.witness_square_hyps` |  |  |
| Lemma 4.1 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.LaczFormal.Thm21.lemma41` | all standard | `Erdos634.Draft.LaczFormal.Thm21.lemma41_witness` |  |  |
| Theorem 2.2<br><sub>countably many similarity classes</sub> | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.Wk23Thm22Wit.thm22_pres`<br>`Erdos634.Draft.Wk23Thm22Wit.thm22_refl`<br>`Erdos634.Laczkovich9z4.thm22` | all standard | `Erdos634.Draft.Wk23Thm22Wit.thm22_pres_nonvacuous`<br>`Erdos634.Draft.Wk23Thm22Wit.regPoly_nonempty`<br>Limited: Records flag: the witness does not exhibit a pair of non-similar polygons. |  |  |
| Lemma 4.6 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.Wk26L4678Print.lemma46_print` | all standard | `Erdos634.Draft.Wk26L4678Print.lemma46_witness`<br>Limited: The kite branch is unwitnessed. |  |  |
| Lemma 4.7 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.Wk26L4678Print.lemma47_print` | all standard | `Erdos634.Draft.Wk26L4678Print.lemma47_witness`<br>Limited: The kite branch is unwitnessed. |  |  |
| Lemma 4.8 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.Wk26L4678Print.lemma48_print` | all standard | `Erdos634.Draft.Wk26L4678Print.lemma48_witness_print`<br>Limited: The kite branch is unwitnessed. |  |  |
| Theorem 2.1 (main)<br><sub>classification of convex polygons with regular tilings, nine cases</sub> | PRINT-FALSE-REPAIRED | internal read recorded | `Erdos634.Draft.LaczFormal.RG.theorem21_unconditional`<br>`Erdos634.Draft.LaczFormal.RG.theorem21_unconditional_printed_v` | all standard | `Erdos634.Draft.LaczFormal.RG.assembly_witness_unc` | A Lean proof that the printed statement, with the labels alpha and beta fixed, is false as stated (clause (v); explicit instance). Context that belongs to this finding: the paper's own proof of Lemma 6.3, the step that produces (v), interchanges alpha and beta, saying their roles are symmetric; so the corrected form (alpha and beta possibly interchanged), which is proved, is plausibly what was meant. |  |
| Theorem 2.1 (v) orientation<br><sub>the orientation in clause (v)</sub> | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.LaczFormal.RG.thm21_v_orientation`<br>`Erdos634.Draft.LaczFormal.RG.theorem21_unconditional_printed_v` | all standard | none recorded |  |  |
| Theorem 2.1 (v),(vi) central symmetry<br><sub>central symmetry in clauses (v), (vi)</sub> | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.LaczFormal.CS.theorem21_unconditional_geometric`<br>`Erdos634.Draft.LaczFormal.CS.theorem21_unconditional_geometric_v`<br>`Erdos634.Draft.LaczFormal.CS.theorem21_unconditional_geometric_vi` | all standard | `Erdos634.Draft.LaczFormal.CS.pgPoly_centrallySymmetric`<br>`Erdos634.Draft.LaczFormal.RG.rDiss_regular` (not checked)<br>Limited: rDiss_regular gives the hypotheses on a tiling that lands in conclusion (i) or (iv); the (v)/(vi) branch is exercised only on a parallelogram polygon. No tiling in case (v) or (vi) is recorded. Caution (automatic text check): no listed witness has a dissection or tiling structure in its type (checked in Lean, through three levels of project definitions), although a listed theorem is about tilings. Such a declaration may state only a conclusion, an instance of part of the hypotheses, or hide the tiling inside a definition: read it and its proof before treating it as a witness. |  |  |
| Theorem 2.1 existence (i)-(viii)<br><sub>existence of each case (the ninth is excepted in the paper)</sub> | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.Wk89.thm21_exist_i_printed`<br>`Erdos634.Draft.Wk87.exist_ii_reg_all`<br>`Erdos634.Draft.Wk87.exist_iii_reg_all`<br>`Erdos634.Draft.Wk40.thm21_exist_iv`<br>`Erdos634.Draft.Wk59.thm21_exist_v_both`<br>`Erdos634.Draft.Wk36.thm21_exist_vi`<br>`Erdos634.Draft.Wk35.thm21_exist_vii`<br>`Erdos634.Draft.Wk43.thm21_exist_viii` | all standard | the listed theorems are existence statements |  |  |
| Remark 2.3 | DONE | internal read recorded | `Erdos634.Draft.LaczWrap3Rem23Set.remark23_set` | all standard | `Erdos634.Draft.L32FanN.remark23_N5`<br>Limited: The named instance is the case N = 5. Irregularity is stated in Lean for one labelling of the angles; for all labellings it is a hand check. |  | names follow the later record |
| Theorem 3.1<br><sub>polygons with infinitely many tile shapes</sub> | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.Wk69.thm31_printed` | all standard | none recorded |  |  |
| Theorem 3.4(i)<br><sub>regular polygons: finitely many tiles</sub> | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.Wk67.thm34i` | all standard | none recorded |  |  |
| Theorem 3.4(iii) | NOT-FORMALIZED | none recorded | none | - | - |  |  |
| Lemma 3.5 | NOT-FORMALIZED | none recorded | none | - | - |  |  |
| Theorem 3.6<br><sub>tiles of a rectangle</sub> | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Laczkovich.L3xxB.thm36_iff` | all standard | `Erdos634.Laczkovich.L3xxA.witness_thm36` |  |  |
| Lemma 4.2<br><sub>local graph lemma</sub> | PARTIAL | internal read recorded | `Erdos634.Draft.LaczFormal.RG.Wk30L42.lemma42_poly_print` | all standard | Possibly vacuous: No instance of the full hypothesis set is recorded; the statement may be vacuous. | Partial witness: every hypothesis except the fan condition HasFansC (in practice, convexity), on a non-convex region. The row is not decided. |  |
| Lemma 4.3 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.LaczFormal.RG.Wk30L43C.lemma43_i_poly_print`<br>`Erdos634.Draft.LaczFormal.RG.Wk77.lemma43_ii_supported`<br>`Erdos634.Draft.LaczFormal.RG.Wk30L43C.lemma43_iii_poly_print` | all standard | none recorded |  | names follow the later record |
| Lemma 4.4 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.LaczFormal.RG.Wk30L43C.lemma44_i_poly_print`<br>`Erdos634.Draft.LaczFormal.RG.Wk77.lemma44_ii_supported` | all standard | none recorded |  | names follow the later record |
| Lemma 4.5<br><sub>local block lemma</sub> | PARTIAL | internal read recorded (it notes possible vacuity) | `Erdos634.Draft.LaczFormal.RG.Wk77.lemma45_poly`<br>`Erdos634.Draft.Wk27L45Block.Lemma45Block` | all standard | Possibly vacuous: No instance in the printed (convex) setting is recorded; the statement may be vacuous there. | Reduction: in a convex regular tiling satisfying NotComb, an instance of the block exists exactly when the graph Gamma_c is non-empty; one special case is contradictory. The row is not decided. |  |
| Lemma 6.1 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.Wk24L63Print.lemma61_print` | all standard | none recorded |  | names follow the later record |
| Lemma 6.2<br><sub>local lemma</sub> | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.LaczFormal.RG.Wk86D.lemma62_printed_all` | all standard | Limited: Partial: the equal-angles kite clause has no kite instance. |  |  |
| Lemma 6.3 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.Wk24L63Print.lemma63_print` | all standard | none recorded |  | names follow the later record |
| Lemma 7.1<br><sub>out-degree and in-degree</sub> | PRINT-FALSE-REPAIRED | internal read recorded | `Erdos634.Draft.LaczFormal.RegFan.printed_L71_330_false`<br>`Erdos634.Draft.LaczFormal.RG.caseIIIa_repaired` | all standard | none recorded |  |  |
| Lemma 7.2<br><sub>the invariant on small polygons</sub> | PARTIAL | internal read recorded | `Erdos634.Draft.LaczFormal.Wk78.lemma72_printed` | all standard | `Erdos634.Draft.LaczFormal.Wk78.lemma72_printed_witness` |  |  |
| Lemma 8.1<br><sub>graph lemma, gamma = pi/3</sub> | PARTIAL<br>LIMITED (not VERIFIED) (internal) | internal read recorded | `Erdos634.Draft.LaczFormal.Wk78.lemma81_printed` | all standard | `Erdos634.Draft.LaczFormal.Wk78.lemma81_witness`<br>Limited: The graph clauses (i), (ii) are witnessed only by the empty graph; clause (iii) is witnessed at a real boundary vertex. | Reduction only: every graph edge lies on a directed cycle. Whether the graph can be non-empty is still open. |  |
| Lemma 9.1<br><sub>graph lemma, gamma = pi/2</sub> | PARTIAL<br>LIMITED (not VERIFIED) (internal) | internal read recorded | `Erdos634.Draft.LaczFormal.Wk78.lemma91_printed` | all standard | `Erdos634.Draft.LaczFormal.Wk78.lemma91_witness`<br>Limited: The graph clauses (i), (ii) are witnessed only by the empty graph; clause (iii) is non-trivial. | Under the hypotheses of the printed-form Lean statement the graph of clauses (i), (ii) is always empty, so no non-empty witness can exist. This does not make the lemma wrong: the clauses hold, and clause (iii) is unaffected. |  |

## Details

Given for theorems, for every entry with a restriction, and for entries with notes. "Hypotheses" are the binders of proposition type exactly as Lean prints them (white space collapsed). Data binders (the tiling, angles, numbers) are not repeated. A short list can hide strong assumptions inside a structure or a definition: read those definitions too.

### Theorem 2.4 (consequences when two angle counts agree)

* Entry `A-Thm2.4`. Status: DONE; VERIFIED (internal). Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: `Erdos634.Laczkovich9.thm24_witness`; `Erdos634.Laczkovich9.csym_octagon`; Caution (automatic text check): no listed witness has a dissection or tiling structure in its type (checked in Lean, through three levels of project definitions), although a listed theorem is about tilings. Such a declaration may state only a conclusion, an instance of part of the hypotheses, or hide the tiling inside a definition: read it and its proof before treating it as a witness.
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Laczkovich9.thm24_2012_csym` in `lean/Erdos634/Draft/LaczFormal9m.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  h : ∃ idx, (∀ (i : Fin N) (v : Fin 3), Erdos634.TilePlacement.angleAt T.C.model ((idx i) v) = Erdos634.TilePlacement.angleAt (T.C.tile i) v) ∧ ((∀ (X : Erdos634.Geometry.Plane), Erdos634.Draft.LaczFormal.Thm21.cntR T.C idx X 0 = Erdos634.Draft.LaczFormal.Thm21.cntR T.C idx X 1) ∨ (∀ (X : Erdos634.Geometry.Plane), Erdos634.Draft.LaczFormal.Thm21.cntR T.C idx X 0 = Erdos634.Draft.LaczFormal.Thm21.cntR T.C idx X 2) ∨ ∀ (X : Erdos634.Geometry.Plane), Erdos634.Draft.LaczFormal.Thm21.cntR T.C idx X 1 = Erdos634.Draft.LaczFormal.Thm21.cntR T.C idx X 2)
conclusion:
  M ≤ 6 ∨ ((∀ (i : Fin M), T.P.side i = T.P.side 0) ∧ ∀ (i : Fin M), T.P.angle i = T.P.angle 0) ∨ Erdos634.Draft.LaczFormal.Thm21.RationalPoly T.P ∧ Erdos634.Laczkovich9.CentSym T.P ∨ Erdos634.Draft.LaczFormal.Thm21.Comm (Erdos634.TilePlacement.sideOpp T.C.model 0) (Erdos634.TilePlacement.sideOpp T.C.model 1) ∧ Erdos634.Draft.LaczFormal.Thm21.Comm (Erdos634.TilePlacement.sideOpp T.C.model 1) (Erdos634.TilePlacement.sideOpp T.C.model 2) ∧ Erdos634.Draft.LaczFormal.Thm21.Comm (Erdos634.TilePlacement.sideOpp T.C.model 0) (Erdos634.TilePlacement.sideOpp T.C.model 2)
```

### Theorem 3.4(ii) (regular polygons: the angles of a regular tiling)

* Entry `A-Thm3.4(ii)`. Status: DONE; VERIFIED (internal). Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: `Erdos634.Laczkovich9.thm34ii_witness`
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Laczkovich9.thm34ii_2012` in `lean/Erdos634/Draft/LaczFormal9g.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hM : M ≠ 3 ∧ M ≠ 4 ∧ M ≠ 6
  hside : ∀ (i : Fin M), T.P.side i = T.P.side 0
  hang : ∀ (i : Fin M), T.P.angle i = T.P.angle 0
  h : ∃ idx, (∀ (i : Fin N) (v : Fin 3), Erdos634.TilePlacement.angleAt T.C.model ((idx i) v) = Erdos634.TilePlacement.angleAt (T.C.tile i) v) ∧ ((∀ (X : Erdos634.Geometry.Plane), Erdos634.Draft.LaczFormal.Thm21.cntR T.C idx X 0 = Erdos634.Draft.LaczFormal.Thm21.cntR T.C idx X 1) ∨ (∀ (X : Erdos634.Geometry.Plane), Erdos634.Draft.LaczFormal.Thm21.cntR T.C idx X 0 = Erdos634.Draft.LaczFormal.Thm21.cntR T.C idx X 2) ∨ ∀ (X : Erdos634.Geometry.Plane), Erdos634.Draft.LaczFormal.Thm21.cntR T.C idx X 1 = Erdos634.Draft.LaczFormal.Thm21.cntR T.C idx X 2)
conclusion:
  ∃ σ, Erdos634.TilePlacement.angleAt T.C.model (σ 0) = Real.pi / 2 - Real.pi / ↑M ∧ Erdos634.TilePlacement.angleAt T.C.model (σ 1) = Real.pi / 2 - Real.pi / ↑M ∧ Erdos634.TilePlacement.angleAt T.C.model (σ 2) = 2 * Real.pi / ↑M
```

### Theorem 3.3 (tiles of the equilateral triangle)

* Entry `A-Thm3.3`. Status: DONE; VERIFIED (internal). Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: `Erdos634.Draft.LaczFormal.RG.sincomm_irr_family_wit_1215`; `Erdos634.Draft.LaczFormal.RG.thm33_only_if_wit`
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.LaczThm33If.thm33_iff` in `lean/Erdos634/Draft/LaczFormalThm33if5.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hx : 0 < x
  hy : 0 < y
  hz : 0 < z
  hsum : x + y + z = Real.pi
conclusion:
  Erdos634.LaczThm33If.Thm33If x y z ↔ ∃ ρ, Erdos634.LaczThm33If.Thm33Clauses (![x, y, z] (ρ 0)) (![x, y, z] (ρ 1)) (![x, y, z] (ρ 2))
```

### Lemma 3.8 (rectangle tiled by right triangles)

* Entry `A-Lem3.8`. Status: DONE; VERIFIED (unordered reading only) (internal). Statement read: internal read recorded.
* Assumptions and limits: Records: the leg ratio is concluded up to inversion (unordered reading), which is weaker than the literal wording.
* Witness: `Erdos634.Laczkovich.L2B7G.lemma38_witness` (not checked); `Erdos634.Laczkovich.L2B7G.lemma38_witness_square` (not checked); `Erdos634.Laczkovich.Hyg2.lemma38_irregular_witness` (not checked); Limited: The witnesses lemma38_witness, lemma38_witness_square and lemma38_irregular_witness apply the theorem to region dissections; they need a Lean type check for this release. core345 is an arithmetic sub-lemma, not a witness.

`Erdos634.Laczkovich.L2B7F.lemma38` in `lean/Erdos634/Draft/LaczFormal2B7F.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hu : u ≠ 0
  hw : w ≠ 0
  hperp : u.ofLp 0 * w.ofLp 0 + u.ofLp 1 * w.ofLp 1 = 0
  hreg : C.region = Erdos634.Draft.LaczFormal.Thm21.pgramSet O u w
  hik : i ≠ k
  hij : i ≠ j
  hkj : k ≠ j
  hj : Erdos634.TilePlacement.angleAt C.model j = Real.pi / 2
conclusion:
  Erdos634.Laczkovich.L2B7A.LegRat (Erdos634.TilePlacement.sideOpp C.model i / Erdos634.TilePlacement.sideOpp C.model k) (‖w‖ / ‖u‖)
definition:
  Erdos634.Laczkovich.L2B7A.LegRat := fun r ρ => ∃ q, r = ↑q * ρ ∨ r = ↑q * ρ⁻¹
```

`Erdos634.Laczkovich.L2B6A.core345` [auxiliary: helper, ingredient or statement definition; not the printed statement] in `lean/Erdos634/Draft/LaczFormal2B6A.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hc : 0 < c
  hs : 0 < s
  hcs : c ^ 2 + s ^ 2 = 1
  hirr : Irrational c
  hind : Erdos634.Laczkovich.L2B6A.SinInd c s
  ht : 0 < t
  h : (↑x * c + ↑y * s + ↑z) * (↑u * c + ↑v * s + ↑w) = ↑t / 2 * c * s
conclusion:
  x = 0 ∧ v = 0 ∧ z = 0 ∧ w = 0 ∨ y = 0 ∧ u = 0 ∧ z = 0 ∧ w = 0
```

### Theorem 2.2 (countably many similarity classes)

* Entry `A-Thm2.2`. Status: DONE; VERIFIED (internal). Statement read: internal read recorded.
* Assumptions and limits: Both readings of similarity are stated (orientation preserving: thm22_pres; with reflections: thm22_refl). Records: the witnesses do not exhibit two non-similar polygons.
* Witness: `Erdos634.Draft.Wk23Thm22Wit.thm22_pres_nonvacuous`; `Erdos634.Draft.Wk23Thm22Wit.regPoly_nonempty`; Limited: Records flag: the witness does not exhibit a pair of non-similar polygons.
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.Wk23Thm22Wit.thm22_pres` in `lean/Erdos634/Draft/Wk23Thm22Wit.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  ∃ K, K.Countable ∧ ∀ (R : Erdos634.Laczkovich9z4.RegPoly), ∃ R' ∈ K, Erdos634.Draft.Wk23Thm22Wit.SimPres R.P.carrier R'.P.carrier
```

`Erdos634.Draft.Wk23Thm22Wit.thm22_refl` in `lean/Erdos634/Draft/Wk23Thm22Wit.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  ∃ K, K.Countable ∧ ∀ (R : Erdos634.Laczkovich9z4.RegPoly), ∃ R' ∈ K, Erdos634.Laczkovich9z3.SimSet R.P.carrier R'.P.carrier
```

`Erdos634.Laczkovich9z4.thm22` in `lean/Erdos634/Draft/LaczFormal9z4.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  ∃ K, K.Countable ∧ ∀ (R : Erdos634.Laczkovich9z4.RegPoly), ∃ R' ∈ K, Erdos634.Laczkovich9z3.SimSet R.P.carrier R'.P.carrier
```

### Theorem 2.1 (main) (classification of convex polygons with regular tilings, nine cases)

* Entry `A-Thm2.1 (main)`. Status: PRINT-FALSE-REPAIRED. Statement read: internal read recorded.
* Assumptions and limits: theorem21_unconditional assumes only a regular tiling, but in clause (v) it allows either ratio sin(alpha)/sin(beta) or its inverse. With the labels of alpha and beta fixed the printed wording of (v) is false as stated; the corrected form, allowing alpha and beta to be interchanged, is theorem21_unconditional_printed_v. 'Regular' is read with labelled angles. The recorded status rests on a hand argument together with a Lean existence theorem (a later Lean proof of the falsity is listed as pending). Context: the paper'''s own proof of Lemma 6.3, the step that produces (v), interchanges alpha and beta by symmetry, so the corrected form is plausibly what was meant.
* Witness: `Erdos634.Draft.LaczFormal.RG.assembly_witness_unc`
* **Pending (not yet approved; does not change the status above):** A Lean proof that the printed statement, with the labels alpha and beta fixed, is false as stated (clause (v); explicit instance). Context that belongs to this finding: the paper's own proof of Lemma 6.3, the step that produces (v), interchanges alpha and beta, saying their roles are symmetric; so the corrected form (alpha and beta possibly interchanged), which is proved, is plausibly what was meant.
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.LaczFormal.RG.theorem21_unconditional` in `lean/Erdos634/Draft/LaczFormalThm21Final.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  Erdos634.Draft.LaczFormal.Thm21.Theorem21
definition:
  Erdos634.Draft.LaczFormal.Thm21.Theorem21 := ∀ (N M : ℕ) [inst : NeZero M] (T : Erdos634.Draft.LaczFormal.Thm21.PolyTiling N M), Erdos634.Draft.LaczFormal.Thm21.RegularPQ T.C → Erdos634.Draft.LaczFormal.Thm21.Thm21Concl T.C T.P
```

`Erdos634.Draft.LaczFormal.RG.theorem21_unconditional_printed_v` in `lean/Erdos634/Draft/LaczFormalThm21vFix.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hreg : Erdos634.Draft.LaczFormal.Thm21.RegularPQ T.C
conclusion:
  Erdos634.Draft.LaczFormal.RG.Thm21ConclP T.C T.P ∨ Erdos634.Draft.LaczFormal.Thm21.RegularPQ (Erdos634.Draft.LaczFormal.RG.relabel T.C Erdos634.Draft.LaczFormal.RG.sw01) ∧ Erdos634.Draft.LaczFormal.RG.Concl5P (Erdos634.Draft.LaczFormal.RG.relabel T.C Erdos634.Draft.LaczFormal.RG.sw01) T.P
```

`Erdos634.Draft.Wk107.not_thm21PrintedFixedLabels` [pending] in `lean/Erdos634/Draft/Wk107A.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  ¬Erdos634.Draft.Wk107.Thm21PrintedFixedLabels
```

`Erdos634.Draft.Wk107.thm21_fixed_labels_counterexample` [pending] in `lean/Erdos634/Draft/Wk107A.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  ∃ N T, T.P = Erdos634.Draft.Wk107.oct4 ∧ Erdos634.TilePlacement.angleAt T.C.model 0 = Erdos634.Draft.Wk89.be ∧ Erdos634.TilePlacement.angleAt T.C.model 1 = Erdos634.Draft.Wk89.al ∧ Erdos634.TilePlacement.angleAt T.C.model 2 = Real.pi / 4 ∧ (Erdos634.Draft.Wk89.be ≠ Erdos634.Draft.Wk89.al ∧ Erdos634.Draft.Wk89.be ≠ Real.pi / 4 ∧ Erdos634.Draft.Wk89.al ≠ Real.pi / 4) ∧ Erdos634.Draft.LaczFormal.Thm21.RegularPQ T.C ∧ (∀ (X : Erdos634.Geometry.Plane), {p | (T.C.tile p.1).pts p.2 = X ∧ Erdos634.TilePlacement.angleAt (T.C.tile p.1) p.2 = Erdos634.Draft.Wk89.be}.card = {p | (T.C.tile p.1).pts p.2 = X ∧ Erdos634.TilePlacement.angleAt (T.C.tile p.1) p.2 = Erdos634.Draft.Wk89.al}.card) ∧ ¬Erdos634.Draft.LaczFormal.RG.Thm21ConclP T.C T.P ∧ Erdos634.Draft.LaczFormal.Thm21.RegularPQ (Erdos634.Draft.LaczFormal.RG.relabel T.C Erdos634.Draft.LaczFormal.RG.sw01) ∧ Erdos634.Draft.LaczFormal.RG.Concl5P (Erdos634.Draft.LaczFormal.RG.relabel T.C Erdos634.Draft.LaczFormal.RG.sw01) T.P
```

`Erdos634.Draft.Wk107.Thm21PrintedFixedLabels` [pending] in `lean/Erdos634/Draft/Wk107A.lean` (def; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  Prop
definition:
  Erdos634.Draft.Wk107.Thm21PrintedFixedLabels := ∀ (N M : ℕ) [inst : NeZero M] (T : Erdos634.Draft.LaczFormal.Thm21.PolyTiling N M), Erdos634.Draft.LaczFormal.Thm21.RegularPQ T.C → Erdos634.Draft.LaczFormal.RG.Thm21ConclP T.C T.P
```

`Erdos634.Draft.Wk107.oct4_satisfies_printed_v` [pending] in `lean/Erdos634/Draft/Wk107B.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  ∃ N T, T.P = Erdos634.Draft.Wk107.oct4 ∧ Erdos634.Draft.LaczFormal.Thm21.RegularPQ T.C ∧ Erdos634.TilePlacement.angleAt T.C.model 0 = Erdos634.Draft.Wk89.al ∧ Erdos634.TilePlacement.angleAt T.C.model 1 = Erdos634.Draft.Wk89.be ∧ Erdos634.TilePlacement.angleAt T.C.model 2 = Real.pi / 4 ∧ Erdos634.Draft.LaczFormal.CS.Concl5G T.C T.P
```

### Theorem 2.1 (v) orientation (the orientation in clause (v))

* Entry `A-Thm2.1 (v) orientation`. Status: DONE; VERIFIED (internal). Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: none recorded

`Erdos634.Draft.LaczFormal.RG.thm21_v_orientation` in `lean/Erdos634/Draft/LaczFormalThm21vFix.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  Erdos634.Draft.LaczFormal.Thm21.Concl5 C P ↔ Erdos634.Draft.LaczFormal.RG.Concl5P C P ∨ Erdos634.Draft.LaczFormal.RG.Concl5P (Erdos634.Draft.LaczFormal.RG.relabel C Erdos634.Draft.LaczFormal.RG.sw01) P
```

`Erdos634.Draft.LaczFormal.RG.theorem21_unconditional_printed_v` in `lean/Erdos634/Draft/LaczFormalThm21vFix.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hreg : Erdos634.Draft.LaczFormal.Thm21.RegularPQ T.C
conclusion:
  Erdos634.Draft.LaczFormal.RG.Thm21ConclP T.C T.P ∨ Erdos634.Draft.LaczFormal.Thm21.RegularPQ (Erdos634.Draft.LaczFormal.RG.relabel T.C Erdos634.Draft.LaczFormal.RG.sw01) ∧ Erdos634.Draft.LaczFormal.RG.Concl5P (Erdos634.Draft.LaczFormal.RG.relabel T.C Erdos634.Draft.LaczFormal.RG.sw01) T.P
```

### Theorem 2.1 (v),(vi) central symmetry (central symmetry in clauses (v), (vi))

* Entry `A-Thm2.1 (v),(vi) central symmetry`. Status: DONE; VERIFIED (internal). Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: `Erdos634.Draft.LaczFormal.CS.pgPoly_centrallySymmetric`; `Erdos634.Draft.LaczFormal.RG.rDiss_regular` (not checked); Limited: rDiss_regular gives the hypotheses on a tiling that lands in conclusion (i) or (iv); the (v)/(vi) branch is exercised only on a parallelogram polygon. No tiling in case (v) or (vi) is recorded. Caution (automatic text check): no listed witness has a dissection or tiling structure in its type (checked in Lean, through three levels of project definitions), although a listed theorem is about tilings. Such a declaration may state only a conclusion, an instance of part of the hypotheses, or hide the tiling inside a definition: read it and its proof before treating it as a witness.

`Erdos634.Draft.LaczFormal.CS.theorem21_unconditional_geometric` in `lean/Erdos634/Draft/LaczFormalThm21cs.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hreg : Erdos634.Draft.LaczFormal.Thm21.RegularPQ T.C
conclusion:
  Erdos634.Draft.LaczFormal.CS.Thm21ConclG T.C T.P ∨ Erdos634.Draft.LaczFormal.Thm21.RegularPQ (Erdos634.Draft.LaczFormal.RG.relabel T.C Erdos634.Draft.LaczFormal.RG.sw01) ∧ Erdos634.Draft.LaczFormal.CS.Concl5G (Erdos634.Draft.LaczFormal.RG.relabel T.C Erdos634.Draft.LaczFormal.RG.sw01) T.P
```

`Erdos634.Draft.LaczFormal.CS.theorem21_unconditional_geometric_v` in `lean/Erdos634/Draft/LaczFormalThm21cs.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hreg : Erdos634.Draft.LaczFormal.Thm21.RegularPQ T.C
conclusion:
  (Erdos634.Draft.LaczFormal.RG.Concl5P T.C T.P → Erdos634.Draft.LaczFormal.CS.CentrallySymmetric T.P) ∧ (Erdos634.Draft.LaczFormal.RG.Concl5P (Erdos634.Draft.LaczFormal.RG.relabel T.C Erdos634.Draft.LaczFormal.RG.sw01) T.P → Erdos634.Draft.LaczFormal.CS.CentrallySymmetric T.P) ∧ (Erdos634.Draft.LaczFormal.CS.Thm21ConclG T.C T.P ∨ Erdos634.Draft.LaczFormal.Thm21.RegularPQ (Erdos634.Draft.LaczFormal.RG.relabel T.C Erdos634.Draft.LaczFormal.RG.sw01) ∧ Erdos634.Draft.LaczFormal.CS.Concl5G (Erdos634.Draft.LaczFormal.RG.relabel T.C Erdos634.Draft.LaczFormal.RG.sw01) T.P)
```

`Erdos634.Draft.LaczFormal.CS.theorem21_unconditional_geometric_vi` in `lean/Erdos634/Draft/LaczFormalThm21cs.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hreg : Erdos634.Draft.LaczFormal.Thm21.RegularPQ T.C
conclusion:
  (Erdos634.Draft.LaczFormal.Thm21.Concl6 T.C T.P → Erdos634.Draft.LaczFormal.CS.CentrallySymmetric T.P) ∧ (Erdos634.Draft.LaczFormal.CS.Thm21ConclG T.C T.P ∨ Erdos634.Draft.LaczFormal.Thm21.RegularPQ (Erdos634.Draft.LaczFormal.RG.relabel T.C Erdos634.Draft.LaczFormal.RG.sw01) ∧ Erdos634.Draft.LaczFormal.CS.Concl5G (Erdos634.Draft.LaczFormal.RG.relabel T.C Erdos634.Draft.LaczFormal.RG.sw01) T.P)
```

### Theorem 2.1 existence (i)-(viii) (existence of each case (the ninth is excepted in the paper))

* Entry `A-Thm2.1 existence (i)-(viii)`. Status: DONE; VERIFIED (internal). Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: the listed theorems are existence statements
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.Wk89.thm21_exist_i_printed` in `lean/Erdos634/Draft/Wk89F.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hpg : P.v 0 + P.v 2 = P.v 1 + P.v 3
  hα : 0 < α
  hβ : 0 < β
  hγ : 0 < γ
  hsum : α + β + γ = Real.pi
  hang : ∃ i, P.angle i = γ
  hp : 0 < p
  hq : 0 < q
  hratio : P.side 0 / P.side 1 = ↑p / ↑q * (Real.sin α / Real.sin β) ∨ P.side 1 / P.side 0 = ↑p / ↑q * (Real.sin α / Real.sin β)
conclusion:
  ∃ T, T.P = P ∧ Erdos634.Draft.LaczFormal.Thm21.RegularPQ T.C ∧ Erdos634.TilePlacement.angleAt T.C.model 0 = α ∧ Erdos634.TilePlacement.angleAt T.C.model 1 = β ∧ Erdos634.TilePlacement.angleAt T.C.model 2 = γ ∧ Erdos634.Draft.LaczFormal.Thm21.Concl1 T.C T.P
```

`Erdos634.Draft.Wk87.exist_ii_reg_all` in `lean/Erdos634/Draft/Wk87C.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hα : 0 < α
  hβ : 0 < β
  hγ : 0 < γ
  hs : α + β + γ = Real.pi
  h1 : Erdos634.Draft.LaczFormal.Thm21.Comm (Real.sin α) (Real.sin γ)
  h2 : Erdos634.Draft.LaczFormal.Thm21.Comm (Real.sin β) (Real.sin γ)
  hrat : Erdos634.Draft.LaczFormal.Thm21.RationalPoly P
  hij : i ≠ j
  hang : ∀ (k : Fin M), k ≠ i → k ≠ j → P.angle k = γ
  hi : P.angle i = ↑m * (α + β)
  hj : P.angle j = ↑n * (α + β)
conclusion:
  ∃ N T, T.P = P ∧ Erdos634.Draft.LaczFormal.Thm21.RegularPQ T.C ∧ Erdos634.Laczkovich9z6.shape T.C = {α, β, γ} ∧ Erdos634.TilePlacement.angleAt T.C.model 0 = α ∧ Erdos634.TilePlacement.angleAt T.C.model 1 = β ∧ Erdos634.TilePlacement.angleAt T.C.model 2 = γ
```

`Erdos634.Draft.Wk87.exist_iii_reg_all` in `lean/Erdos634/Draft/Wk87C.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hα : 0 < α
  hβ : 0 < β
  hγ : 0 < γ
  hs : α + β + γ = Real.pi
  h1 : Erdos634.Draft.LaczFormal.Thm21.Comm (Real.sin α) (Real.sin γ)
  h2 : Erdos634.Draft.LaczFormal.Thm21.Comm (Real.sin β) (Real.sin γ)
  hrat : Erdos634.Draft.LaczFormal.Thm21.RationalPoly P
  hij : i ≠ j
  hang : ∀ (k : Fin M), k ≠ i → k ≠ j → P.angle k = α + β
  hi : P.angle i = ↑m * γ
  hj : P.angle j = ↑n * γ
conclusion:
  ∃ N T, T.P = P ∧ Erdos634.Draft.LaczFormal.Thm21.RegularPQ T.C ∧ Erdos634.Laczkovich9z6.shape T.C = {α, β, γ} ∧ Erdos634.TilePlacement.angleAt T.C.model 0 = α ∧ Erdos634.TilePlacement.angleAt T.C.model 1 = β ∧ Erdos634.TilePlacement.angleAt T.C.model 2 = γ
```

`Erdos634.Draft.Wk40.thm21_exist_iv` in `lean/Erdos634/Draft/Wk40F.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hside : ∀ (i : Fin 3), P.side i = P.side 0
  hα : 0 < α
  hβ : 0 < β
  hsum : α + β + γ = Real.pi
  hγ : γ = Real.pi / 3 ∨ γ = 2 * Real.pi / 3
  hab : Erdos634.Draft.LaczFormal.Thm21.Comm (Real.sin α) (Real.sin β)
  hbg : Erdos634.Draft.LaczFormal.Thm21.Comm (Real.sin β) (Real.sin γ)
  hag : Erdos634.Draft.LaczFormal.Thm21.Comm (Real.sin α) (Real.sin γ)
conclusion:
  ∃ N T, T.P = P ∧ Erdos634.Draft.LaczFormal.Thm21.RegularPQ T.C ∧ Erdos634.TilePlacement.angleAt T.C.model 0 = α ∧ Erdos634.TilePlacement.angleAt T.C.model 1 = β ∧ Erdos634.TilePlacement.angleAt T.C.model 2 = γ ∧ Erdos634.Draft.LaczFormal.Thm21.Concl4 T.C T.P
```

`Erdos634.Draft.Wk59.thm21_exist_v_both` in `lean/Erdos634/Draft/Wk59C.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hM : M = 2 * k
  hk : 4 ≤ k
  hrat : Erdos634.Draft.LaczFormal.Thm21.RationalPoly P
  hα : 0 < α
  hβ : 0 < β
  hsum : α + β + γ = Real.pi
  hang : ∀ (i : Fin M), P.angle i = α + β
  hsym : ∀ (i : Fin M), P.side i = P.side (i + Fin.ofNat M k)
  hq : q = Real.sin α / Real.sin β
  ha : ∀ (n : ℕ), a n = if rev = true then P.side (s - Fin.ofNat M n - 1) else P.side (s + Fin.ofNat M n)
  hgeo : ∀ (n : ℕ), n + 2 < k → a (n + 1) = q * a n
  hbd : q ^ (k - 1) * a 0 ≤ a (k - 1)
conclusion:
  ∃ N T, T.P = P ∧ Erdos634.Draft.LaczFormal.Thm21.RegularPQ T.C ∧ Erdos634.TilePlacement.angleAt T.C.model 0 = α ∧ Erdos634.TilePlacement.angleAt T.C.model 1 = β ∧ Erdos634.TilePlacement.angleAt T.C.model 2 = γ ∧ Erdos634.Draft.LaczFormal.Thm21.Concl5 T.C T.P
```

`Erdos634.Draft.Wk36.thm21_exist_vi` in `lean/Erdos634/Draft/Wk36E2.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hrat : Erdos634.Draft.LaczFormal.Thm21.RationalPoly P
  hsym : ∀ (i : Fin 6), P.side i = P.side (i + 3)
  hang : ∀ (i : Fin 6), P.angle i = 2 * Real.pi / 3
  hα : 0 < α
  hβ : 0 < β
  hsum : α + β + γ = Real.pi
  hγ : γ = Real.pi / 3 ∨ γ = 2 * Real.pi / 3
  hq : ∃ q, Real.sin α / Real.sin β = ↑q
conclusion:
  ∃ N T, T.P = P ∧ Erdos634.Draft.LaczFormal.Thm21.RegularPQ T.C ∧ Erdos634.TilePlacement.angleAt T.C.model 0 = α ∧ Erdos634.TilePlacement.angleAt T.C.model 1 = β ∧ Erdos634.TilePlacement.angleAt T.C.model 2 = γ ∧ Erdos634.Draft.LaczFormal.Thm21.Concl6 T.C T.P
```

`Erdos634.Draft.Wk35.thm21_exist_vii` in `lean/Erdos634/Draft/Wk35VII.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hside : ∀ (i : Fin M), P.side i = P.side 0
  hang : ∀ (i : Fin M), P.angle i = P.angle 0
  hα : α = Real.pi / 2 - Real.pi / ↑M
  hβ : β = Real.pi / 2 - Real.pi / ↑M
  hγ : γ = 2 * Real.pi / ↑M
conclusion:
  ∃ T, T.P = P ∧ Erdos634.Draft.LaczFormal.Thm21.RegularPQ T.C ∧ Erdos634.TilePlacement.angleAt T.C.model 0 = α ∧ Erdos634.TilePlacement.angleAt T.C.model 1 = β ∧ Erdos634.TilePlacement.angleAt T.C.model 2 = γ ∧ Erdos634.Draft.LaczFormal.Thm21.Concl7 T.C T.P
```

`Erdos634.Draft.Wk43.thm21_exist_viii` in `lean/Erdos634/Draft/Wk43F.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hM : M ≤ 6
  hrat : Erdos634.Draft.LaczFormal.Thm21.RationalPoly P
  hang : ∀ (i : Fin M), P.angle i = Real.pi / 3 ∨ P.angle i = 2 * Real.pi / 3
  hα : α = Real.pi / 6
  hβ : β = Real.pi / 6
  hγ : γ = 2 * Real.pi / 3
conclusion:
  ∃ N T, T.P = P ∧ Erdos634.Draft.LaczFormal.Thm21.RegularPQ T.C ∧ Erdos634.TilePlacement.angleAt T.C.model 0 = α ∧ Erdos634.TilePlacement.angleAt T.C.model 1 = β ∧ Erdos634.TilePlacement.angleAt T.C.model 2 = γ ∧ Erdos634.Draft.LaczFormal.Thm21.Concl8 T.C T.P
```

### Theorem 3.1 (polygons with infinitely many tile shapes)

* Entry `A-Thm3.1`. Status: DONE; VERIFIED (internal). Statement read: internal read recorded.
* Assumptions and limits: Records: the counting is of unordered angle triples.
* Witness: none recorded
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.Wk69.thm31_printed` in `lean/Erdos634/Draft/Wk69H.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  Erdos634.Laczkovich9z6.Thm31
definition:
  Erdos634.Laczkovich9z6.Thm31 := ∀ (M : ℕ) [inst : NeZero M] (P : Erdos634.Draft.LaczFormal.Thm21.ConvPoly M), (Erdos634.Laczkovich9z6.Spec P).Infinite ↔ Erdos634.Laczkovich9z6.RegTri P ∨ Erdos634.Laczkovich9z6.IsPara P ∨ Erdos634.Laczkovich9z6.Cond3 P
```

### Theorem 3.4(i) (regular polygons: finitely many tiles)

* Entry `A-Thm3.4(i)`. Status: DONE; VERIFIED (internal). Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: none recorded
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.Wk67.thm34i` in `lean/Erdos634/Draft/Wk67D.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  Erdos634.Laczkovich9z6.Thm34i
definition:
  Erdos634.Laczkovich9z6.Thm34i := ∀ (N : ℕ) [inst : NeZero N], N ≠ 3 → N ≠ 4 → N ≠ 6 → ∀ (P : Erdos634.Draft.LaczFormal.Thm21.ConvPoly N), Erdos634.Laczkovich9z6.RegNgon P → (Erdos634.Laczkovich9z6.Spec P).Finite
```

### Theorem 3.4(iii)

* Entry `A-Thm3.4(iii)`. Status: NOT-FORMALIZED. Statement read: none recorded.
* Assumptions and limits: No Lean statement. Records: the paper cites a work that was not available.
* Witness: -

### Lemma 3.5

* Entry `A-Lem3.5`. Status: NOT-FORMALIZED. Statement read: none recorded.
* Assumptions and limits: No Lean statement. Records: needs a degree fact on cos(pi/N) that was not formalised.
* Witness: -

### Theorem 3.6 (tiles of a rectangle)

* Entry `A-Thm3.6`. Status: DONE; VERIFIED (internal). Statement read: internal read recorded.
* Assumptions and limits: Records: stated for any parallelogram with perpendicular sides; a printed area constant differs by a factor; the statement is not affected.
* Witness: `Erdos634.Laczkovich.L3xxA.witness_thm36`

`Erdos634.Laczkovich.L3xxB.thm36_iff` in `lean/Erdos634/Draft/LaczFormal3xxB.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hu : u ≠ 0
  hw : w ≠ 0
  hperp : u.ofLp 0 * w.ofLp 0 + u.ofLp 1 * w.ofLp 1 = 0
  hα : 0 < α
  hβ : 0 < β
  hγ : 0 < γ
  hsum : α + β + γ = Real.pi
conclusion:
  (∃ N C, C.region = Erdos634.Draft.LaczFormal.Thm21.pgramSet O u w ∧ ∃ σ, ∀ (t : Fin 3), Erdos634.TilePlacement.angleAt C.model (σ t) = ![α, β, γ] t) ↔ Erdos634.Laczkovich.L3xxB.Cond ![α, β, γ] (‖w‖ / ‖u‖)
```

### Lemma 4.2 (local graph lemma)

* Entry `A-Lem4.2`. Status: PARTIAL. Statement read: internal read recorded.
* Assumptions and limits: Needs a non-empty graph edge (GaEdge) and a normal head together with non-commensurability (NotComb); no instance of the full set in the printed setting is known to the records.
* Witness: Possibly vacuous: No instance of the full hypothesis set is recorded; the statement may be vacuous.
* **Pending (not yet approved; does not change the status above):** Partial witness: every hypothesis except the fan condition HasFansC (in practice, convexity), on a non-convex region. The row is not decided.

`Erdos634.Draft.LaczFormal.RG.Wk30L42.lemma42_poly_print` in `lean/Erdos634/Draft/Wk30L42Print.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hidx : ∀ (i : Fin N) (k k' : Fin 3), dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts ((idx i) k)) (D.model.pts ((idx i) k'))
  hidxA : ∀ (i : Fin N) (v : Fin 3), D.model.angleAt ((idx i) v) = (D.tile i).angleAt v
  hnc : Erdos634.Draft.LaczFormal.Graph.NotComb (Erdos634.Draft.LaczFormal.RG.slen D 0) (Erdos634.Draft.LaczFormal.RG.slen D 1) (Erdos634.Draft.LaczFormal.RG.slen D 2)
  hE : Erdos634.Draft.LaczFormal.RG.GaEdge D.toRegionDissection (Erdos634.Draft.LaczFormal.RG.slen D 0) X H
  hn : Erdos634.Draft.LaczFormal.RG.cnt D idx H 0 = Erdos634.Draft.LaczFormal.RG.cnt D idx H 1 ∧ Erdos634.Draft.LaczFormal.RG.cnt D idx H 0 = Erdos634.Draft.LaczFormal.RG.cnt D idx H 2
conclusion:
  ∃ H', Erdos634.Draft.LaczFormal.RG.GaEdge D.toRegionDissection (Erdos634.Draft.LaczFormal.RG.slen D 0) H H'
```

`Erdos634.Draft.LaczFormal.RG.Wk105B.lemma42_partial_witness` [pending] in `lean/Erdos634/Draft/Wk105B.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  ∃ E jdx X H, (∀ (i : Fin 5) (k k' : Fin 3), dist ((E.tile i).pts k) ((E.tile i).pts k') = dist (E.model.pts ((jdx i) k)) (E.model.pts ((jdx i) k'))) ∧ (∀ (i : Fin 5) (v : Fin 3), E.model.angleAt ((jdx i) v) = (E.tile i).angleAt v) ∧ Erdos634.Draft.LaczFormal.Graph.NotComb (Erdos634.Draft.LaczFormal.RG.slen E 0) (Erdos634.Draft.LaczFormal.RG.slen E 1) (Erdos634.Draft.LaczFormal.RG.slen E 2) ∧ Erdos634.Draft.LaczFormal.RG.GaEdge E.toRegionDissection (Erdos634.Draft.LaczFormal.RG.slen E 0) X H ∧ (Erdos634.Draft.LaczFormal.RG.cnt E jdx H 0 = Erdos634.Draft.LaczFormal.RG.cnt E jdx H 1 ∧ Erdos634.Draft.LaczFormal.RG.cnt E jdx H 0 = Erdos634.Draft.LaczFormal.RG.cnt E jdx H 2) ∧ ¬Convex ℝ E.region
```

### Lemma 4.5 (local block lemma)

* Entry `A-Lem4.5`. Status: PARTIAL. Statement read: internal read recorded (it notes possible vacuity).
* Assumptions and limits: Assumes a local configuration (Lemma45Block) in a regular tiling; no instance in the convex setting is known to the records.
* Witness: Possibly vacuous: No instance in the printed (convex) setting is recorded; the statement may be vacuous there.
* **Pending (not yet approved; does not change the status above):** Reduction: in a convex regular tiling satisfying NotComb, an instance of the block exists exactly when the graph Gamma_c is non-empty; one special case is contradictory. The row is not decided.

`Erdos634.Draft.LaczFormal.RG.Wk77.lemma45_poly` in `lean/Erdos634/Draft/Wk77B.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hreg : D.region = P.carrier
  hidx : ∀ (i : Fin N) (k k' : Fin 3), dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts ((idx i) k)) (D.model.pts ((idx i) k'))
  hidxA : ∀ (i : Fin N) (v : Fin 3), D.model.angleAt ((idx i) v) = (D.tile i).angleAt v
  hregc : ∀ (X : Erdos634.Geometry.Plane), Erdos634.Draft.LaczFormal.RG.cnt D idx X 0 = Erdos634.Draft.LaczFormal.RG.cnt D idx X 1
  h : Erdos634.Draft.Wk27L45Block.Lemma45Block D X Y V i i' d
conclusion:
  Erdos634.Draft.Wk27L45Block.Lemma45Concl D V
definition:
  Erdos634.Draft.Wk27L45Block.Lemma45Concl := fun {N} D V => ∃ H, Erdos634.Draft.LaczFormal.RG.GcEdge D V H
```

`Erdos634.Draft.Wk27L45Block.Lemma45Block` in `lean/Erdos634/Draft/Wk27L45Block.lean` (inductive/structure; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  Prop
```

`Erdos634.Draft.LaczFormal.RG.Wk105.exists_block_iff_exists_gcEdge` [pending] in `lean/Erdos634/Draft/Wk105A.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hreg : D.region = P.carrier
  h : Erdos634.Draft.LaczFormal.RG.CaseC D idx
conclusion:
  (∃ X Y V i i' d, Erdos634.Draft.Wk27L45Block.Lemma45Block D X Y V i i' d) ↔ ∃ X H, Erdos634.Draft.LaczFormal.RG.GcEdge D X H
```

`Erdos634.Draft.LaczFormal.RG.Wk105.block_of_gcEdge` [pending] in `lean/Erdos634/Draft/Wk105A.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  h : Erdos634.Draft.LaczFormal.RG.CaseC D idx
  hE : Erdos634.Draft.LaczFormal.RG.GcEdge D X H
conclusion:
  ∃ X' Y i i' d, Erdos634.Draft.Wk27L45Block.Lemma45Block D X' Y H i i' d
```

`Erdos634.Draft.LaczFormal.RG.Wk105.block_unsat_of_comm` [pending] in `lean/Erdos634/Draft/Wk105A.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hreg : D.region = P.carrier
  hidx : ∀ (i : Fin N) (k k' : Fin 3), dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts ((idx i) k)) (D.model.pts ((idx i) k'))
  hidxA : ∀ (i : Fin N) (v : Fin 3), D.model.angleAt ((idx i) v) = (D.tile i).angleAt v
  hregc : ∀ (X : Erdos634.Geometry.Plane), Erdos634.Draft.LaczFormal.RG.cnt D idx X 0 = Erdos634.Draft.LaczFormal.RG.cnt D idx X 1
  hab : Erdos634.Draft.LaczFormal.Thm21.Comm (Erdos634.Draft.LaczFormal.RG.slen D 0) (Erdos634.Draft.LaczFormal.RG.slen D 1)
  hac : ¬Erdos634.Draft.LaczFormal.Thm21.Comm (Erdos634.Draft.LaczFormal.RG.slen D 0) (Erdos634.Draft.LaczFormal.RG.slen D 2)
  hb : Erdos634.Draft.Wk27L45Block.Lemma45Block D X Y V i i' d
conclusion:
  False
```

### Lemma 7.1 (out-degree and in-degree)

* Entry `A-Lem7.1`. Status: PRINT-FALSE-REPAIRED. Statement read: internal read recorded.
* Assumptions and limits: Clause (i) is false as stated in one case (printed_L71_330_false; the counterexample is due to Beeson and Zhang). caseIIIa_repaired proves, by a different route, the conclusion needed in that case, for a regular tiling with gamma = 2 pi/3 and NotComb.
* Witness: none recorded

`Erdos634.Draft.LaczFormal.RegFan.printed_L71_330_false` in `lean/Erdos634/Draft/LaczFormalBZFlaw.lean` (theorem; axioms: propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  ¬Erdos634.Draft.LaczFormal.RegFan.PrintedL71_330
```

`Erdos634.Draft.LaczFormal.RG.caseIIIa_repaired` in `lean/Erdos634/Draft/LaczFormalBZBridge.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hreg : Erdos634.Draft.LaczFormal.Thm21.RegularPQ T.C
  hγ : Erdos634.TilePlacement.angleAt T.C.model 2 = 2 * Real.pi / 3
  hnc : Erdos634.Draft.LaczFormal.Graph.NotComb (Erdos634.Draft.LaczFormal.RG.slen T.C 0) (Erdos634.Draft.LaczFormal.RG.slen T.C 1) (Erdos634.Draft.LaczFormal.RG.slen T.C 2)
conclusion:
  Erdos634.Draft.LaczFormal.Thm21.Concl1 T.C T.P
definition:
  Erdos634.Draft.LaczFormal.Thm21.Concl1 := fun {N M} [NeZero M] C P => (M = 4 ∧ ∀ (i : Fin M), P.v i + P.v (i + 2) = P.v (i + 1) + P.v (i + 3)) ∧ (∃ i, P.angle i = Erdos634.TilePlacement.angleAt C.model 2) ∧ ((∃ q, P.side 0 / P.side 1 = ↑q * (Real.sin (Erdos634.TilePlacement.angleAt C.model 0) / Real.sin (Erdos634.TilePlacement.angleAt C.model 1))) ∨ ∃ q, P.side 1 / P.side 0 = ↑q * (Real.sin (Erdos634.TilePlacement.angleAt C.model 0) / Real.sin (Erdos634.TilePlacement.angleAt C.model 1)))
```

### Lemma 7.2 (the invariant on small polygons)

* Entry `A-Lem7.2`. Status: PARTIAL. Statement read: internal read recorded.
* Assumptions and limits: Assumes alpha not a rational multiple of pi. Records: the case N = 4 is proved in a repaired form; the other cases match.
* Witness: `Erdos634.Draft.LaczFormal.Wk78.lemma72_printed_witness`

`Erdos634.Draft.LaczFormal.Wk78.lemma72_printed` in `lean/Erdos634/Draft/Wk78A.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hα : ¬∃ r, α = ↑r * Real.pi
conclusion:
  (∀ (P : Erdos634.Draft.LaczFormal.Thm21.ConvPoly 3), Erdos634.Draft.LaczFormal.Wk78.Angles3 P → P.Phi α hα = 3 * P.side 0) ∧ (∀ (P : Erdos634.Draft.LaczFormal.Thm21.ConvPoly 4), Erdos634.Draft.LaczFormal.Wk78.Angles3 P → P.side 2 < P.side 0 → P.Phi α hα = 3 * P.side 3) ∧ (∀ (P : Erdos634.Draft.LaczFormal.Thm21.ConvPoly 5), Erdos634.Draft.LaczFormal.Wk78.Angles3 P → P.angle 1 = Real.pi / 3 → (∀ (i : Fin 5), i ≠ 1 → P.angle i = 2 * Real.pi / 3) → P.Phi α hα = 3 * P.side 3) ∧ ∀ (P : Erdos634.Draft.LaczFormal.Thm21.ConvPoly 6), Erdos634.Draft.LaczFormal.Wk78.Angles3 P → P.Phi α hα = P.side 0 - P.side 1 + P.side 2 - P.side 3 + P.side 4 - P.side 5
```

### Lemma 8.1 (graph lemma, gamma = pi/3)

* Entry `A-Lem8.1`. Status: PARTIAL; LIMITED (not VERIFIED) (internal). Statement read: internal read recorded.
* Assumptions and limits: Hypotheses: regular tiling, equal counts, gamma = pi/3, NotComb. Limitation is in the witness, not the statement.
* Witness: `Erdos634.Draft.LaczFormal.Wk78.lemma81_witness`; Limited: The graph clauses (i), (ii) are witnessed only by the empty graph; clause (iii) is witnessed at a real boundary vertex.
* **Pending (not yet approved; does not change the status above):** Reduction only: every graph edge lies on a directed cycle. Whether the graph can be non-empty is still open.

`Erdos634.Draft.LaczFormal.Wk78.lemma81_printed` in `lean/Erdos634/Draft/Wk78B.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hidxA : ∀ (i : Fin N) (v : Fin 3), Erdos634.TilePlacement.angleAt T.C.model ((idx i) v) = Erdos634.TilePlacement.angleAt (T.C.tile i) v
  hregc : ∀ (X : Erdos634.Geometry.Plane), Erdos634.Draft.LaczFormal.Thm21.cntR T.C idx X 0 = Erdos634.Draft.LaczFormal.Thm21.cntR T.C idx X 1
  hγ : Erdos634.TilePlacement.angleAt T.C.model 2 = Real.pi / 3
  hnc : Erdos634.Draft.LaczFormal.Graph.NotComb (Erdos634.Draft.LaczFormal.RG.slen T.C 0) (Erdos634.Draft.LaczFormal.RG.slen T.C 1) (Erdos634.Draft.LaczFormal.RG.slen T.C 2)
conclusion:
  (∀ (v : ↥(Erdos634.Draft.LaczFormal.RG.vtxSet T.C.toRegionDissection)), {e ∈ Erdos634.Draft.LaczFormal.RG.GEset T.C idx | e.1 = v}.card = {e ∈ Erdos634.Draft.LaczFormal.RG.GEset T.C idx | e.2 = v}.card) ∧ (∀ (X H : Erdos634.Geometry.Plane), X ∉ interior T.P.carrier → ¬Erdos634.Draft.LaczFormal.RG.GE T.C idx X H) ∧ ∀ (V : Erdos634.Geometry.Plane), (∃ j k, (T.C.tile j).pts k = V) → V ∉ interior T.P.carrier → (∀ (k : Fin M), V ≠ T.P.v k) → Erdos634.Draft.LaczFormal.Thm21.cntR T.C idx V 0 = 1 ∧ Erdos634.Draft.LaczFormal.Thm21.cntR T.C idx V 1 = 1 ∧ Erdos634.Draft.LaczFormal.Thm21.cntR T.C idx V 2 = 1
```

`Erdos634.Draft.LaczFormal.Wk106.lemma81_edge_on_cycle` [pending] in `lean/Erdos634/Draft/Wk106A.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hidxA : ∀ (i : Fin N) (v : Fin 3), Erdos634.TilePlacement.angleAt T.C.model ((idx i) v) = Erdos634.TilePlacement.angleAt (T.C.tile i) v
  hregc : ∀ (X : Erdos634.Geometry.Plane), Erdos634.Draft.LaczFormal.Thm21.cntR T.C idx X 0 = Erdos634.Draft.LaczFormal.Thm21.cntR T.C idx X 1
  hγ : Erdos634.TilePlacement.angleAt T.C.model 2 = Real.pi / 3
  hnc : Erdos634.Draft.LaczFormal.Graph.NotComb (Erdos634.Draft.LaczFormal.RG.slen T.C 0) (Erdos634.Draft.LaczFormal.RG.slen T.C 1) (Erdos634.Draft.LaczFormal.RG.slen T.C 2)
  hXH : Erdos634.Draft.LaczFormal.RG.GE T.C idx X H
conclusion:
  ∃ n v, 0 < n ∧ v 0 = X ∧ v 1 = H ∧ (∀ (k : ℕ), Erdos634.Draft.LaczFormal.RG.GE T.C idx (v k) (v (k + 1))) ∧ (∀ (k : ℕ), v (k + n) = v k) ∧ Set.InjOn v (Set.Iio n)
```

### Lemma 9.1 (graph lemma, gamma = pi/2)

* Entry `A-Lem9.1`. Status: PARTIAL; LIMITED (not VERIFIED) (internal). Statement read: internal read recorded.
* Assumptions and limits: Hypotheses: regular tiling, equal counts, gamma = pi/2, NotComb. Limitation is in the witness, not the statement.
* Witness: `Erdos634.Draft.LaczFormal.Wk78.lemma91_witness`; Limited: The graph clauses (i), (ii) are witnessed only by the empty graph; clause (iii) is non-trivial.
* **Pending (not yet approved; does not change the status above):** Under the hypotheses of the printed-form Lean statement the graph of clauses (i), (ii) is always empty, so no non-empty witness can exist. This does not make the lemma wrong: the clauses hold, and clause (iii) is unaffected.

`Erdos634.Draft.LaczFormal.Wk78.lemma91_printed` in `lean/Erdos634/Draft/Wk78C.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hidxA : ∀ (i : Fin N) (v : Fin 3), Erdos634.TilePlacement.angleAt T.C.model ((idx i) v) = Erdos634.TilePlacement.angleAt (T.C.tile i) v
  hregc : ∀ (X : Erdos634.Geometry.Plane), Erdos634.Draft.LaczFormal.Thm21.cntR T.C idx X 0 = Erdos634.Draft.LaczFormal.Thm21.cntR T.C idx X 1
  hγ : Erdos634.TilePlacement.angleAt T.C.model 2 = Real.pi / 2
  hnc : Erdos634.Draft.LaczFormal.Graph.NotComb (Erdos634.Draft.LaczFormal.RG.slen T.C 0) (Erdos634.Draft.LaczFormal.RG.slen T.C 1) (Erdos634.Draft.LaczFormal.RG.slen T.C 2)
conclusion:
  (∀ (v : ↥(Erdos634.Draft.LaczFormal.RG.vtxSet T.C.toRegionDissection)), {e ∈ Erdos634.Draft.LaczFormal.RG.GAset T.C | e.1 = v}.card = {e ∈ Erdos634.Draft.LaczFormal.RG.GAset T.C | e.2 = v}.card) ∧ (∀ (X H : Erdos634.Geometry.Plane), X ∉ interior T.P.carrier → ¬Erdos634.Draft.LaczFormal.RG.GaEdge T.C.toRegionDissection (Erdos634.Draft.LaczFormal.RG.slen T.C 0) X H) ∧ ∃ i m, 0 < m ∧ T.P.side i = ↑m * Erdos634.Draft.LaczFormal.RG.slen T.C 0
```

`Erdos634.Draft.LaczFormal.Wk106.lemma91_Ga_empty` [pending] in `lean/Erdos634/Draft/Wk106F.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hidxA : ∀ (i : Fin N) (v : Fin 3), Erdos634.TilePlacement.angleAt T.C.model ((idx i) v) = Erdos634.TilePlacement.angleAt (T.C.tile i) v
  hregc : ∀ (X : Erdos634.Geometry.Plane), Erdos634.Draft.LaczFormal.Thm21.cntR T.C idx X 0 = Erdos634.Draft.LaczFormal.Thm21.cntR T.C idx X 1
  hγ : Erdos634.TilePlacement.angleAt T.C.model 2 = Real.pi / 2
  hnc : Erdos634.Draft.LaczFormal.Graph.NotComb (Erdos634.Draft.LaczFormal.RG.slen T.C 0) (Erdos634.Draft.LaczFormal.RG.slen T.C 1) (Erdos634.Draft.LaczFormal.RG.slen T.C 2)
conclusion:
  ¬Erdos634.Draft.LaczFormal.RG.GaEdge T.C.toRegionDissection (Erdos634.Draft.LaczFormal.RG.slen T.C 0) X H
```

`Erdos634.Draft.LaczFormal.Wk78.lemma91_printed_data_is_empty` [pending] in `lean/Erdos634/Draft/Wk106G.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hidxA : ∀ (i : Fin N) (v : Fin 3), Erdos634.TilePlacement.angleAt T.C.model ((idx i) v) = Erdos634.TilePlacement.angleAt (T.C.tile i) v
  hregc : ∀ (X : Erdos634.Geometry.Plane), Erdos634.Draft.LaczFormal.Thm21.cntR T.C idx X 0 = Erdos634.Draft.LaczFormal.Thm21.cntR T.C idx X 1
  hγ : Erdos634.TilePlacement.angleAt T.C.model 2 = Real.pi / 2
  hnc : Erdos634.Draft.LaczFormal.Graph.NotComb (Erdos634.Draft.LaczFormal.RG.slen T.C 0) (Erdos634.Draft.LaczFormal.RG.slen T.C 1) (Erdos634.Draft.LaczFormal.RG.slen T.C 2)
conclusion:
  ((∀ (v : ↥(Erdos634.Draft.LaczFormal.RG.vtxSet T.C.toRegionDissection)), {e ∈ Erdos634.Draft.LaczFormal.RG.GAset T.C | e.1 = v}.card = {e ∈ Erdos634.Draft.LaczFormal.RG.GAset T.C | e.2 = v}.card) ∧ (∀ (X H : Erdos634.Geometry.Plane), X ∉ interior T.P.carrier → ¬Erdos634.Draft.LaczFormal.RG.GaEdge T.C.toRegionDissection (Erdos634.Draft.LaczFormal.RG.slen T.C 0) X H) ∧ ∃ i m, 0 < m ∧ T.P.side i = ↑m * Erdos634.Draft.LaczFormal.RG.slen T.C 0) ∧ Erdos634.Draft.LaczFormal.RG.GAset T.C = ∅ ∧ ∀ (X H : Erdos634.Geometry.Plane), ¬Erdos634.Draft.LaczFormal.RG.GaEdge T.C.toRegionDissection (Erdos634.Draft.LaczFormal.RG.slen T.C 0) X H
```
