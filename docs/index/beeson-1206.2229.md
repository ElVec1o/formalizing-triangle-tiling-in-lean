# M. Beeson, arXiv:1206.2229

Item numbers follow arXiv version 4 as used in the project records.

[Back to the index](../INDEX.md). How to check a row: [CHECKING.md](../CHECKING.md). All reads are internal; no outside check.

| Item | Status | Statement read | Lean declarations | Axioms | Witness | Pending (not yet approved) | Remarks |
|---|---|---|---|---|---|---|---|
| Lemma 1 | DONE | internal read recorded | `Erdos634.BeesonCol6.lemma1_full`<br>`Erdos634.BeesonH1.lemma1_unconditional` | all standard | none recorded |  |  |
| Lemma 2 | DONE | internal read recorded | `Erdos634.BeesonRow.lemma25` | all standard | none recorded |  |  |
| Lemma 3 | DONE | internal read recorded | `Erdos634.BeesonRow2.lemma3` | all standard | none recorded |  |  |
| Lemma 4 | DONE | internal read recorded | `Erdos634.BeesonRow.lemma26` | all standard | none recorded |  |  |
| Lemma 5 | DONE | internal read recorded | `Erdos634.BeesonColoring.lemma5` | all standard | none recorded |  |  |
| Lemma 6 | DONE | internal read recorded | `Erdos634.BeesonColoring.lemma6` | all standard | none recorded |  |  |
| Lemma 7 | DONE | internal read recorded | `Erdos634.BeesonFan3.l7_side` | all standard | `Erdos634.BeesonFan3.l7_side_witness`<br>Limited: Witness is a one-tile dissection, where the conclusion is trivial; no multi-tile instance with an obtuse tile is recorded. |  |  |
| Lemma 8<br><sub>side with two longest-side edges, obtuse tile</sub> | DONE-WITH-HYPOTHESIS | none recorded (the record marks it unaudited) | `Erdos634.BeesonL8Cor.lemma8_two_c_edges` | all standard | `Erdos634.Draft.BeesonFan10.lemma8_applies_on_143`<br>Limited: Settled 2026-12-10 (internal records): the witness Erdos634.Draft.BeesonFan10.lemma8_applies_on_143 applies the theorem to a 143-tile tiling; the older record "no witness" is superseded. Not re-checked in Lean for this release. |  |  |
| Lemma 9 | DONE | internal read recorded | `Erdos634.BeesonRow2.lemma9` | all standard | none recorded |  |  |
| Lemma 10 | DONE | internal read recorded | `Erdos634.BeesonColoring.lemma10` | all standard | none recorded |  |  |
| Lemma 11 | DONE | internal read recorded | `Erdos634.BeesonColoring.lemma11` | all standard | none recorded |  |  |
| Lemma 12 | DONE | internal read recorded | `Erdos634.BeesonColoring2.lemma12_printed_h1unc` | all standard | `Erdos634.BeesonColoring2.lemma12_wit77` |  |  |
| Theorem 1 | DONE | internal read recorded | `Erdos634.BeesonColoring.thm1`<br>`Erdos634.BeesonColoring.thm1_colouring` | all standard | none recorded |  |  |
| Lemma 13 | DONE | internal read recorded | `Erdos634.BeesonColoring.thm1_colouring` | all standard | none recorded |  |  |
| Lemma 14 | DONE | internal read recorded | `Erdos634.Draft.BeesonRF19.linkC_head_interior`<br>`Erdos634.Draft.BeesonRF19.linkCPrint_head_interior`<br>`Erdos634.Draft.BeesonRF19.linkC_head_notMem_frontier` (not checked)<br>`Erdos634.Draft.BeesonRF19.linkCPrint_head_notMem_frontier` (not checked) | 2 of 4 checked | `Erdos634.Draft.BeesonRF19.core_witness`<br>No full witness recorded: Only the convex core has a witness. No declaration exhibits a link on a real tiling. Caution (automatic text check): no listed witness has a dissection or tiling structure in its type (checked in Lean, through three levels of project definitions), although a listed theorem is about tilings. Such a declaration may state only a conclusion, an instance of part of the hypotheses, or hide the tiling inside a definition: read it and its proof before treating it as a witness. |  |  |
| Lemma 15 | DONE | internal read recorded | `Erdos634.Draft.BeesonRF20.link_next_a`<br>`Erdos634.Draft.BeesonRF20.link_next_a_print`<br>`Erdos634.Draft.BeesonRF20.hnext_a`<br>`Erdos634.Draft.BeesonRF20.lemma15_degrees_a`<br>`Erdos634.Draft.BeesonRF20.lemma15_no_boundary_start_a`<br>`Erdos634.Draft.BeesonRF19.lemma15_indeg` | all standard | Limited: The angle hypotheses are witnessed on a 44-tiling; the full hypothesis set is not recorded as witnessed. |  |  |
| Lemma 16<br><sub>end of a reverse arrow</sub> | PARTIAL | none recorded (the record marks it unaudited) | `Erdos634.Draft.BeesonRF20.fan_type`<br>`Erdos634.Draft.BeesonRF20.tail_interior`<br>`Erdos634.Draft.BeesonRF20.arrow_spokes`<br>`Erdos634.Draft.BeesonRF20.tail_no_mismatch`<br>`Erdos634.Draft.BeesonRF20.hatchet_core`<br>`Erdos634.Draft.BeesonRF20.mace_core`<br>`Erdos634.Draft.BeesonRF20.lemma16_pattern` | all standard | No full witness recorded: No instance of the arrow hypotheses on a real tiling. |  |  |
| Theorem 2<br><sub>a graph-theoretic exclusion theorem</sub> | NOT-FORMALIZED | none recorded | `Erdos634.BeesonGraph.beeson_thm2_skeleton`<br>`Erdos634.ExclusionCriterion.leg_exclusion_iff` | all standard | - |  |  |
| Lemma 17 | DONE | internal read recorded | `Erdos634.BeesonRow2.lemma17` | all standard | `Erdos634.BeesonRow.wit_h1_234` |  |  |
| Lemma 18 | DONE | internal read recorded | `Erdos634.BeesonRow2.lemma18` | all standard | none recorded |  |  |
| Lemma 19 | DONE | internal read recorded | `Erdos634.BeesonFan3.lemma19_target`<br>`Erdos634.BeesonFan3.lemma19_target_target` | all standard | `Erdos634.BeesonFan3.lemma19_target_witness`<br>Limited: The witness is degenerate (one equilateral tile); no tiling with both angle parameters positive is recorded. |  |  |
| Lemma 20 | DONE | internal read recorded | `Erdos634.Draft.BeesonMap18c.lemma20_unique`<br>`Erdos634.Draft.BeesonMap18c.lemma20_unique_phi` | all standard | `Erdos634.Draft.BeesonMap18c.wit_lemma20` |  |  |
| Lemma 21<br><sub>signs of two direction invariants on tile edges</sub> | DONE-WITH-HYPOTHESIS | none recorded | `Erdos634.BeesonFan4.tile_vals`<br>`Erdos634.BeesonFan4.mkCode` | all standard | `Erdos634.Draft.BeesonMap32a.theorem3_free_reflected_witness` |  |  |
| Lemma 22 | DONE | internal read recorded | `Erdos634.Draft.BeesonMap29a.lemma22` | all standard | `Erdos634.Draft.BeesonMap29a.wit_lemma22` |  |  |
| Theorem 3<br><sub>invariants of a tiling</sub> | DONE | internal read recorded | `Erdos634.Draft.BeesonMap32b.theorem3_printed`<br>`Erdos634.BeesonFan4.theorem3_free` | all standard | `Erdos634.BeesonFan4.theorem3_free_witness`<br>`Erdos634.Draft.BeesonMap32a.theorem3_free_reflected_witness` |  |  |
| Lemma 23<br><sub>values of the invariants at the target sides</sub> | DONE-WITH-HYPOTHESIS | none recorded | `Erdos634.BeesonFan4.side_vals`<br>`Erdos634.BeesonFan4.lemma23_row1` (not checked)<br>`Erdos634.BeesonFan4.lemma23_row2` (not checked)<br>`Erdos634.BeesonFan4.lemma23_row3` (not checked)<br>`Erdos634.BeesonFan4.lemma23_row4` (not checked)<br>`Erdos634.BeesonFan4.lemma23_row5` (not checked) | 1 of 6 checked | `Erdos634.BeesonFan4.lemma23_witness`<br>Limited: Only the first of the five rows of the table has a real instance. |  |  |
| Lemma 24 | DONE | internal read recorded | `Erdos634.BeesonColoring.sin_table` | all standard | none recorded |  |  |
| Theorem 4<br><sub>invariant values for the five shapes</sub> | DONE | internal read recorded | `Erdos634.BeesonColoring.t4_M1`<br>`Erdos634.BeesonColoring.t4_M2_T5`<br>`Erdos634.BeesonColoring.t4_M2_rows45`<br>`Erdos634.BeesonColoring.t4_final` | all standard | none recorded |  |  |
| Lemma 25<br><sub>boundary formula</sub> | PARTIAL | none recorded (the record marks it unaudited) | `Erdos634.Draft.BeesonRF23.lemma25_maxseg`<br>`Erdos634.Draft.BeesonRF23.interior_sum_by_segment`<br>`Erdos634.Draft.BeesonRF23.class_balance`<br>`Erdos634.Draft.BeesonRF23.eDir_par` | all standard | `Erdos634.Draft.BeesonRF19.lemma25_witness` (not checked)<br>Limited: Witnessed only with the zero weight function. |  |  |
| Lemma 26 | DONE | internal read recorded | `Erdos634.BeesonCol6.relLat_finrank`<br>`Erdos634.BeesonCol6.relLat_finrank_eq_zero_iff`<br>`Erdos634.BeesonCol6.relLat_finrank_eq_two_iff_ratios`<br>`Erdos634.BeesonCol6.quad_rank_zero`<br>`Erdos634.BeesonCol6.quad_rank_one`<br>`Erdos634.BeesonCol6.quad_rank_two` | all standard | `Erdos634.BeesonCol6.wit_rank_two` |  |  |
| Lemma 27 | DONE | internal read recorded | `Erdos634.BeesonColoring.lemma27` | all standard | Limited: Records: arithmetic witness only. |  |  |
| Lemma 28<br><sub>the quadratic parameter kappa</sub> | DONE-WITH-HYPOTHESIS | none recorded | `Erdos634.BeesonCol6.lemma28_props`<br>`Erdos634.BeesonCol6.lemma28_rows_agree`<br>`Erdos634.BeesonCol6.lemma28_shape1`<br>`Erdos634.BeesonCol6.lemma28_shape2`<br>`Erdos634.BeesonCol6.lemma28_shape3`<br>`Erdos634.BeesonCol6.lemma28_shape4`<br>`Erdos634.BeesonCol6.lemma28_shape5` | all standard | `Erdos634.BeesonCol6.lemma28_rows_wit` |  |  |
| Theorem 5 | DONE | internal read recorded | `Erdos634.BeesonColoring.t4_M2_T5` | all standard | Limited: Records: a witness for one row of the statement; no joint witness for all rows. |  |  |
| Theorem 6 | DONE | internal read recorded | `Erdos634.BeesonColoring.t6` (not checked) | 0 of 1 checked | none recorded |  |  |
| Theorem 7 | DONE | internal read recorded | `Erdos634.Draft.BeesonMap28b.triquad_dis` | all standard | none recorded |  |  |
| Theorem 8 | DONE | internal read recorded | `Erdos634.Draft.BeesonMap27c.t10_dis` | all standard | `Erdos634.Draft.BeesonMap28a.t10_witness`<br>`Erdos634.Draft.BeesonMap28a.t10_dis_applied` |  |  |
| Corollary 1 | DONE | internal read recorded | `Erdos634.BeesonRow2.cor1_arith` | all standard | `Erdos634.BeesonRow2.wit_cor1` |  |  |
| Theorem 9 | DONE | internal read recorded | `Erdos634.Draft.BeesonMap27b.t9` | all standard | `Erdos634.Draft.BeesonMap27b.t9_wit` |  |  |
| Corollary 2 | DONE | internal read recorded | `Erdos634.Draft.BeesonMap27b.cor2` | all standard | none recorded |  |  |
| Lemma 29 | DONE | internal read recorded | `Erdos634.BeesonSepCong.lemma29_real` | all standard | `Erdos634.BeesonSepCong.model_scalene`<br>`Erdos634.BeesonSepCong.wit_cong_sep` |  |  |
| Lemma 30<br><sub>tile vertices lie on a lattice</sub> | DONE-WITH-HYPOTHESIS | none recorded | `Erdos634.BeesonCol6.lemma30_lattice`<br>`Erdos634.BeesonSepCong.cong_of_congruent`<br>`Erdos634.BeesonSepCong.sep_of_congruent` | all standard | none recorded |  |  |
| Lemma 31 | DONE | internal read recorded | `Erdos634.Draft.BeesonMap28b.triquad_dis` | all standard | `Erdos634.Draft.BeesonMap28b.triquad_dis_applied` |  |  |
| Lemma 32 | DONE | internal read recorded | `Erdos634.Draft.BeesonMap28b.l32_dis` | all standard | none recorded |  |  |
| Theorem 10 | DONE | internal read recorded | `Erdos634.Draft.BeesonMap27c.t10_dis` | all standard | `Erdos634.Draft.BeesonMap28a.t10_witness` |  |  |
| Lemma 33 | DONE | internal read recorded | `Erdos634.Draft.BeesonMap28b.triquad_dis` | all standard | none recorded |  |  |
| Lemma 34<br><sub>a bound on one edge count</sub> | DONE-WITH-HYPOTHESIS | none recorded | `Erdos634.Draft.BeesonRow4B.l34` | all standard | No full witness recorded: No real tiling satisfying the geometric hypotheses is known. |  |  |
| Lemma 35 | DONE | internal read recorded | `Erdos634.Draft.BeesonMap28b.triquad_dis` | all standard | none recorded |  |  |
| Lemma 36 | DONE | internal read recorded | `Erdos634.Draft.BeesonMap28b.triquad_dis`<br>`Erdos634.BeesonCol5Dmat.l36_main` | all standard | none recorded |  |  |
| Lemma 37<br><sub>divisibility of matrix entries</sub> | DONE-WITH-HYPOTHESIS | none recorded | `Erdos634.BeesonCol3Dmat.l37` | all standard | `Erdos634.BeesonCol3Dmat.l37_wit` |  |  |
| Corollary 3 | DONE-WITH-HYPOTHESIS | internal read recorded | `Erdos634.BeesonRow2.cor3` | all standard | none recorded |  |  |
| Lemma 38<br><sub>side decomposition, one isosceles shape</sub> | DONE-WITH-HYPOTHESIS | none recorded | `Erdos634.Draft.BeesonFan9.lemma38_geom` | all standard | `Erdos634.Draft.BeesonFan10.lemma38_hyps_witness`<br>`Erdos634.Draft.BeesonFan10.lemma38_applies_on_28`<br>Limited: Settled 2026-12-10 (internal records): the witnesses lemma38_hyps_witness and lemma38_applies_on_28 apply the theorem to a 28-tile tiling; the older record "no witness" is superseded. Not re-checked in Lean for this release. |  |  |
| Lemma 39 | DONE | internal read recorded | `Erdos634.BeesonColoring.lemma39` (not checked) | 0 of 1 checked | none recorded |  |  |
| Lemma 40 | DONE | internal read recorded | `Erdos634.Draft.BeesonMap26b.l40_core` (not checked)<br>`Erdos634.Draft.BeesonCol5.lemma40_N17` (not checked) | 0 of 2 checked | none recorded |  |  |
| Lemma 41 | DONE | internal read recorded | `Erdos634.BeesonColoring.lemma41` (not checked) | 0 of 1 checked | none recorded |  |  |
| Lemma 42 | DONE | internal read recorded | `Erdos634.BeesonColoring.lemma42` (not checked) | 0 of 1 checked | none recorded |  |  |
| Lemma 43 | DONE | internal read recorded | `Erdos634.Draft.BeesonMap26b.l43_unc` (not checked) | 0 of 1 checked | none recorded |  |  |
| Theorem 11 | DONE | internal read recorded | `Erdos634.BeesonThm11.beeson_thm11` | all standard | none recorded |  |  |
| Theorem 12 | DONE | internal read recorded | `Erdos634.BeesonMap19d.thm12` | all standard | `Erdos634.BeesonMap19d.thm12_wit` |  |  |
| Lemma 44 | DONE | internal read recorded | `Erdos634.BeesonRow.lemma36` | all standard | none recorded |  |  |
| Lemma 45 | DONE | internal read recorded | `Erdos634.Draft.BeesonMap32b.lemma37_printed_repaired`<br>`Erdos634.BeesonRow.lemma37_exists` | all standard | none recorded |  |  |
| Lemma 46 | DONE | internal read recorded | `Erdos634.BeesonRow2.lemma46` | all standard | none recorded |  |  |
| Lemma 47 | DONE | internal read recorded | `Erdos634.BeesonRow2.lemma47` | all standard | none recorded |  |  |
| Lemma 48 | DONE | internal read recorded | `Erdos634.BeesonCol6.lemma48` | all standard | `Erdos634.BeesonCol6.lemma48_wit` |  |  |
| Theorem 13 | DONE | internal read recorded | `Erdos634.BeesonColoring.thm13` | all standard | `Erdos634.BeesonColoring.W77.thm13_at_77` |  |  |
| Lemma 49 | DONE | internal read recorded | `Erdos634.BeesonColoring.lemma49`<br>`Erdos634.BeesonColoring.lemma49_M_lt` | all standard | `Erdos634.BeesonColoring.thm17_wit77` |  |  |
| Lemma 50 | DONE | internal read recorded | `Erdos634.BeesonMap18d.lemma50_scale`<br>`Erdos634.BeesonMap18d.lemma50_sides` | all standard | `Erdos634.BeesonMap18d.wit_lemma50` |  |  |
| Theorem 14 | DONE | internal read recorded | `Erdos634.BeesonT14General.beeson_thm14` | all standard | none recorded |  |  |
| Theorem 15 | DONE | internal read recorded | `Erdos634.Draft.BeesonMap19a.thm15_only_if_ns` | all standard | none recorded |  |  |
| Theorem 16 | DONE | internal read recorded | `Erdos634.Draft.BeesonMap27a.t16` | all standard | `Erdos634.Draft.BeesonMap27a.t16_wit` |  |  |
| Theorem 17<br><sub>algorithm for the second tiling equation</sub> | DONE-WITH-HYPOTHESIS | none recorded | `Erdos634.BeesonColoring.second_tiling_eq`<br>`Erdos634.BeesonColoring.thm17Sol`<br>`Erdos634.BeesonColoring.thm17_alg_sound`<br>`Erdos634.BeesonColoring.thm17_den_dvd`<br>`Erdos634.BeesonColoring.thm17_num_dvd` | all standard | none recorded |  |  |
| Theorem 18<br><sub>tiling equation, one isosceles shape</sub> | PARTIAL | none recorded | `Erdos634.BaseAlphaBeta.base_alphabeta_not_prime` | all standard | none recorded |  |  |
| Theorem 19<br><sub>second form of the tiling equation</sub> | DONE-WITH-HYPOTHESIS | none recorded (the record marks it unaudited) | `Erdos634.Draft.BeesonMap19c.thm19_arith` | all standard | `Erdos634.Draft.BeesonMap19c.thm19_wit` |  |  |
| Theorem 20 | DONE | internal read recorded | `Erdos634.BeesonThm20.beeson_thm20` | all standard | none recorded |  |  |
| Definition 14 | DONE | internal read recorded | `Erdos634.Draft.BeesonOOSWrap.PrimitiveSides`<br>`Erdos634.Draft.BeesonOOSWrap.exists_primitive`<br>`Erdos634.Draft.BeesonOOSWrap.scalingMu_eq` | all standard | none recorded |  |  |
| Lemma 51 | DONE | internal read recorded | `Erdos634.BeesonColoring.thm21` | all standard | none recorded |  |  |
| Theorem 21 | DONE | internal read recorded | `Erdos634.BeesonColoring.thm21` | all standard | none recorded |  |  |
| Corollary 4<br><sub>shape determines the tile</sub> | DONE-WITH-HYPOTHESIS | none recorded | `Erdos634.Draft.BeesonRow4B.cor4` | all standard | No full witness recorded: No real tiling satisfying the hypotheses is known. |  |  |
| Theorem 22<br><sub>one isosceles shape</sub> | DONE | internal read recorded | `Erdos634.Draft.NSQM.b3prime` | all standard | none recorded |  |  |
| Theorem 23 | DONE | internal read recorded | `Erdos634.LaczL26.beeson_thm23_valid` | all standard | none recorded |  |  |
| Lemma 52 | DONE | internal read recorded | `Erdos634.BeesonLemma52.identity52`<br>`Erdos634.BeesonLemma52.lemma52` | all standard | none recorded |  |  |
| Theorem 24 | DONE | internal read recorded | `Erdos634.BeesonT24Exists.beeson_thm24_exists`<br>`Erdos634.BeesonT24General.beeson_thm24` | all standard | none recorded |  |  |
| Corollary 5 | DONE | internal read recorded | `Erdos634.BeesonCor5.cor5`<br>`Erdos634.BeesonCor5.cor5_rational` | all standard | none recorded |  |  |
| Corollary 6 | DONE | internal read recorded | `Erdos634.Draft.BeesonMap19a.cor6_M_unc`<br>`Erdos634.Draft.BeesonMapFix1.cor6_M_exists_unc_full` (not checked) | 1 of 2 checked | none recorded |  |  |
| Corollary 7 | DONE | internal read recorded | `Erdos634.Draft.BeesonMap19a.cor7_only_if_ns` | all standard | none recorded |  |  |
| Lemma 53 | DONE | internal read recorded | `Erdos634.BeesonColoring.thm21` | all standard | none recorded |  |  |
| Lemma 54<br><sub>relation between two scale parameters</sub> | DONE-WITH-HYPOTHESIS | none recorded | `Erdos634.Draft.BeesonRow4B.l53` | all standard | No full witness recorded: No real tiling satisfying the hypotheses is known. |  |  |
| Lemma 55<br><sub>congruence conditions, one isosceles shape</sub> | PARTIAL | none recorded (the record marks it unaudited) | `Erdos634.Draft.BeesonRow4B.l54_ii`<br>`Erdos634.Draft.BeesonRow4B.l54_iii`<br>`Erdos634.Draft.BeesonRow4B.l55_core`<br>`Erdos634.Draft.BeesonMap30c.l55_k_dvd` | all standard | `Erdos634.Draft.BeesonMap30c.l55_wit` |  |  |
| Corollary 8 | NOT-FORMALIZED | none recorded | none | - | - |  |  |
| Theorem 25 | DONE | internal read recorded | `Erdos634.BeesonColoring.t25_i` (not checked)<br>`Erdos634.BeesonColoring.t25_ii` (not checked) | 0 of 2 checked | `Erdos634.BeesonMap33.t25_ii_primitive_189` (not checked)<br>`Erdos634.BeesonMap33.prim189` (not checked) |  |  |
| Theorem 26 | DONE | internal read recorded | `Erdos634.Geometry.Row11.prime_excluded`<br>`Erdos634.Geometry.Row11.prime_excluded_any_label`<br>`Erdos634.Draft.BeesonMap27a.t27` | all standard | none recorded |  |  |
| Corollary 9 | NOT-FORMALIZED | internal read recorded | none | - | - |  |  |
| Theorem 27<br><sub>no prime N for these shapes</sub> | DONE | internal read recorded | `Erdos634.Draft.BeesonMap27a.t27` | all standard | `Erdos634.Draft.BeesonMap27a.t16_wit`<br>Limited: The recorded witness (a 77-tile tiling) satisfies all hypotheses of t27 except primality of N. |  |  |
| Lemma 8 (companion entry: witness declarations) | NOT-APPLICABLE | none recorded | none | see witness column | `Erdos634.Draft.BeesonFan10.lemma8_applies_on_143` |  |  |
| Lemma 38 (companion entry: witness declarations) | NOT-APPLICABLE | none recorded | none | see witness column | `Erdos634.Draft.BeesonFan10.lemma38_hyps_witness`<br>`Erdos634.Draft.BeesonFan10.lemma38_applies_on_28` |  |  |

## Details

Given for theorems, for every entry with a restriction, and for entries with notes. "Hypotheses" are the binders of proposition type exactly as Lean prints them (white space collapsed). Data binders (the tiling, angles, numbers) are not repeated. A short list can hide strong assumptions inside a structure or a definition: read those definitions too.

### Lemma 8 (side with two longest-side edges, obtuse tile)

* Entry `T-L8`. Status: DONE-WITH-HYPOTHESIS. Statement read: none recorded (the record marks it unaudited).
* Assumptions and limits: Assumes beyond the printed lemma: NotSingleEdge (a condition printed in another lemma, not in this one), Hyp4, the ordering of the two shorter model sides, and alpha not a rational multiple of beta.
* Witness: `Erdos634.Draft.BeesonFan10.lemma8_applies_on_143`; Limited: Settled 2026-12-10 (internal records): the witness Erdos634.Draft.BeesonFan10.lemma8_applies_on_143 applies the theorem to a 143-tile tiling; the older record "no witness" is superseded. Not re-checked in Lean for this release.
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.BeesonL8Cor.lemma8_two_c_edges` in `lean/Erdos634/Draft/BeesonL8Cor.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hN : 0 < N
  hγ : Real.pi / 2 < Erdos634.BeesonMap22a.mA D 2
  hirr : ¬∃ q, Erdos634.BeesonMap22a.mA D 0 = ↑q * Erdos634.BeesonMap22a.mA D 1
  hiii : ∀ (j : Fin 3), D.target.localAngle (D.target.pts j) < Erdos634.BeesonMap22a.mA D 2
  hv5 : Erdos634.Draft.BeesonFan.NotSingleEdge D.toDissection k
  hiv4 : Erdos634.Draft.BeesonFan.Hyp4 D k
  hab : dist (D.model.pts 1) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 2)
conclusion:
  ∃ i i' a a', (i, a) ≠ (i', a') ∧ (Erdos634.SideWall.wallFun D.target k) ((D.tile i).pts a) = 0 ∧ (Erdos634.SideWall.wallFun D.target k) ((D.tile i).pts (a + 1)) = 0 ∧ dist ((D.tile i).pts a) ((D.tile i).pts (a + 1)) = dist (D.model.pts 0) (D.model.pts 1) ∧ (Erdos634.SideWall.wallFun D.target k) ((D.tile i').pts a') = 0 ∧ (Erdos634.SideWall.wallFun D.target k) ((D.tile i').pts (a' + 1)) = 0 ∧ dist ((D.tile i').pts a') ((D.tile i').pts (a' + 1)) = dist (D.model.pts 0) (D.model.pts 1)
```

### Theorem 1

* Entry `T-T1`. Status: DONE. Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: none recorded

`Erdos634.BeesonColoring.thm1` in `lean/Erdos634/Draft/BeesonColoringThm1.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hα : ¬∃ r, α = ↑r * Real.pi
  hrel : 3 * α + 2 * β = Real.pi
  h : D.model.ThreeAlphaData α β a b c
conclusion:
  (D.target.angleAt 0 = α ∧ D.target.angleAt 1 = α ∧ D.target.angleAt 2 = α + 2 * β → ∃ M, 0 < M ∧ ↑M * (a + b + c) = D.target.oppLen 0 + D.target.oppLen 1 + D.target.oppLen 2) ∧ (D.target.angleAt 0 = β ∧ D.target.angleAt 1 = β ∧ D.target.angleAt 2 = 3 * α → ∃ M, 0 < M ∧ ↑M * (a + b + c) = D.target.oppLen 0 + D.target.oppLen 1 + D.target.oppLen 2) ∧ (D.target.angleAt 0 = α + β ∧ D.target.angleAt 1 = α + β ∧ D.target.angleAt 2 = α → ∃ M, 0 < M ∧ ↑M * (a + b + c) = D.target.oppLen 0 + D.target.oppLen 1 - D.target.oppLen 2) ∧ (D.target.angleAt 0 = 2 * α ∧ D.target.angleAt 1 = α ∧ D.target.angleAt 2 = 2 * β → ∃ M, 0 < M ∧ ↑M * (a + b + c) = D.target.oppLen 0 - D.target.oppLen 1 + D.target.oppLen 2) ∧ (D.target.angleAt 0 = 2 * α ∧ D.target.angleAt 1 = β ∧ D.target.angleAt 2 = α + β → ∃ M, 0 < M ∧ ↑M * (a + b + c) = D.target.oppLen 0 - D.target.oppLen 1 + D.target.oppLen 2)
```

`Erdos634.BeesonColoring.thm1_colouring` in `lean/Erdos634/Draft/BeesonColoringThm1Colour.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hα : ¬∃ r, α = ↑r * Real.pi
  hrel : 3 * α + 2 * β = Real.pi
  h : D.model.ThreeAlphaData α β a b c
conclusion:
  have P := fun R => ∃ ε', D.ProperColouring ε' ∧ ∃ M, M = ↑{i | ε' i = 1}.card - ↑{i | ε' i = -1}.card ∧ 0 < M ∧ ↑M * (a + b + c) = R; (D.target.angleAt 0 = α ∧ D.target.angleAt 1 = α ∧ D.target.angleAt 2 = α + 2 * β → P (D.target.oppLen 0 + D.target.oppLen 1 + D.target.oppLen 2)) ∧ (D.target.angleAt 0 = β ∧ D.target.angleAt 1 = β ∧ D.target.angleAt 2 = 3 * α → P (D.target.oppLen 0 + D.target.oppLen 1 + D.target.oppLen 2)) ∧ (D.target.angleAt 0 = α + β ∧ D.target.angleAt 1 = α + β ∧ D.target.angleAt 2 = α → P (D.target.oppLen 0 + D.target.oppLen 1 - D.target.oppLen 2)) ∧ (D.target.angleAt 0 = 2 * α ∧ D.target.angleAt 1 = α ∧ D.target.angleAt 2 = 2 * β → P (D.target.oppLen 0 - D.target.oppLen 1 + D.target.oppLen 2)) ∧ (D.target.angleAt 0 = 2 * α ∧ D.target.angleAt 1 = β ∧ D.target.angleAt 2 = α + β → P (D.target.oppLen 0 - D.target.oppLen 1 + D.target.oppLen 2))
```

### Lemma 16 (end of a reverse arrow)

* Entry `T-L16`. Status: PARTIAL. Statement read: none recorded (the record marks it unaudited).
* Assumptions and limits: Partial: assumes NoRelation, the tail data of the arrow, and that no internal segment passes through the end point (used in the paper without a separate proof). Records: part of the final case is not formalised.
* Witness: No full witness recorded: No instance of the arrow hypotheses on a real tiling.
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.BeesonRF20.fan_type` in `lean/Erdos634/Draft/BeesonRF20F.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hperm : kB = kA + 1 ∧ kG = kA + 2 ∨ kB = kA + 2 ∧ kG = kA + 1
  hrel : 3 * Erdos634.BeesonMap22a.mA D kA + 2 * Erdos634.BeesonMap22a.mA D kB = Real.pi
  hirr : ¬∃ q, Erdos634.BeesonMap22a.mA D kA = ↑q * Real.pi
  hxy : x ≠ y
  hx : (D.tile ↑x).localAngle Q = Erdos634.BeesonMap22a.mA D kG
  hy : (D.tile ↑y).localAngle Q = Erdos634.BeesonMap22a.mA D kG
conclusion:
  ∃ g, (∀ (s : Erdos634.Draft.LaczFormal.Graph.AtV D.toDissection Q), (∃ k, (D.tile ↑s).pts k = Q) ∧ (D.tile ↑s).localAngle Q = Erdos634.BeesonMap22a.mA D (g s)) ∧ ({s | g s = kA}.card = 0 ∧ {s | g s = kB}.card = 1 ∧ {s | g s = kG}.card = 3 ∨ {s | g s = kA}.card = 2 ∧ {s | g s = kB}.card = 2 ∧ {s | g s = kG}.card = 2)
```

`Erdos634.Draft.BeesonRF20.tail_interior` in `lean/Erdos634/Draft/BeesonRF20E.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hperm : kB = kA + 1 ∧ kG = kA + 2 ∨ kB = kA + 2 ∧ kG = kA + 1
  hrel : 3 * Erdos634.BeesonMap22a.mA D kA + 2 * Erdos634.BeesonMap22a.mA D kB = Real.pi
  hT : Erdos634.Draft.BeesonRF20.RevArrowTail D kG b P Q σ i3 i4 m3 m4
conclusion:
  Q ∈ interior D.target.carrier
```

`Erdos634.Draft.BeesonRF20.arrow_spokes` in `lean/Erdos634/Draft/BeesonRF20E.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hT : Erdos634.Draft.BeesonRF20.RevArrowTail D kG b P Q σ i3 i4 m3 m4
conclusion:
  ∃ x y, ↑x = i3 ∧ ↑y = i4 ∧ (σ = true → Erdos634.Draft.LaczFormal.Graph.Par (F.q x) (Erdos634.Draft.LaczFormal.Graph.toV2 (P - Q)) ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.q x) = b ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.Par (F.p y) (Erdos634.Draft.LaczFormal.Graph.toV2 (P - Q)) ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.p y) = b ^ 2) ∧ (σ = false → Erdos634.Draft.LaczFormal.Graph.Par (F.p x) (Erdos634.Draft.LaczFormal.Graph.toV2 (P - Q)) ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.p x) = b ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.Par (F.q y) (Erdos634.Draft.LaczFormal.Graph.toV2 (P - Q)) ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.q y) = b ^ 2)
```

`Erdos634.Draft.BeesonRF20.tail_no_mismatch` in `lean/Erdos634/Draft/BeesonRF20G.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hperm : kB = kA + 1 ∧ kG = kA + 2 ∨ kB = kA + 2 ∧ kG = kA + 1
  hrel : 3 * Erdos634.BeesonMap22a.mA D kA + 2 * Erdos634.BeesonMap22a.mA D kB = Real.pi
  hirr : ¬∃ q, Erdos634.BeesonMap22a.mA D kA = ↑q * Real.pi
  ha : Erdos634.EdgeWordConversion.sideLen D 2 = dist (D.model.pts (kA + 1)) (D.model.pts (kA + 2))
  hno : Erdos634.Draft.BeesonL77.NoRelation D
  hQ : Q ∈ interior D.target.carrier
  hxy : x ≠ y
  hx : (D.tile ↑x).localAngle Q = Erdos634.BeesonMap22a.mA D kG
  hy : (D.tile ↑y).localAngle Q = Erdos634.BeesonMap22a.mA D kG
  hNL : ∀ (U R : Erdos634.Geometry.Plane), Erdos634.Draft.BeesonL71.InternalSeg D.toDissection U R → Q ∉ openSegment ℝ U R
  hvy : ∃ k, (D.tile ↑y').pts k = Q
  hvz : ∃ k, (D.tile ↑z').pts k = Q
  hpar : Erdos634.Draft.LaczFormal.Graph.Par (F.p z') (F.q y')
  hmm : Erdos634.Draft.LaczFormal.Graph.nsq (F.q y') = Erdos634.EdgeWordConversion.sideLen D 2 ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.p z') ≠ Erdos634.EdgeWordConversion.sideLen D 2 ^ 2 ∨ Erdos634.Draft.LaczFormal.Graph.nsq (F.q y') ≠ Erdos634.EdgeWordConversion.sideLen D 2 ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.p z') = Erdos634.EdgeWordConversion.sideLen D 2 ^ 2
conclusion:
  False
```

`Erdos634.Draft.BeesonRF20.hatchet_core` in `lean/Erdos634/Draft/BeesonRF20I.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hall : ∀ (k : Fin 3), k = kA ∨ k = kB ∨ k = kG
  n1 : kA ≠ kB
  n2 : kA ≠ kG
  n3 : kB ≠ kG
  hab : a2 ≠ b2
  hac : a2 ≠ c2
  hlenB : ∀ (s : Erdos634.Draft.LaczFormal.Graph.AtV D Q), g s = kB → Erdos634.Draft.LaczFormal.Graph.nsq (F.p s) = a2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.q s) = c2 ∨ Erdos634.Draft.LaczFormal.Graph.nsq (F.p s) = c2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.q s) = a2
  hlenG : ∀ (s : Erdos634.Draft.LaczFormal.Graph.AtV D Q), g s = kG → Erdos634.Draft.LaczFormal.Graph.nsq (F.p s) = a2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.q s) = b2 ∨ Erdos634.Draft.LaczFormal.Graph.nsq (F.p s) = b2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.q s) = a2
  hnm : ∀ (y z : Erdos634.Draft.LaczFormal.Graph.AtV D Q), Erdos634.Draft.LaczFormal.Graph.Par (F.p z) (F.q y) → ¬(Erdos634.Draft.LaczFormal.Graph.nsq (F.q y) = a2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.p z) ≠ a2 ∨ Erdos634.Draft.LaczFormal.Graph.nsq (F.q y) ≠ a2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.p z) = a2)
  hA0 : {s | g s = kA}.card = 0
  hB1 : {s | g s = kB}.card = 1
  hG3 : {s | g s = kG}.card = 3
  hgu : g u = kG
  hgv : g v = kG
  hqu : Erdos634.Draft.LaczFormal.Graph.nsq (F.q u) = b2
  hpv : Erdos634.Draft.LaczFormal.Graph.nsq (F.p v) = b2
  hu : F.e t = Sum.inl u
  hv : F.e (t + 1) = Sum.inl v
conclusion:
  ∃ m y z, F.e m = Sum.inl y ∧ F.e (m + 1) = Sum.inl z ∧ (g y = kB ∧ g z = kG ∨ g y = kG ∧ g z = kB) ∧ (Erdos634.Draft.LaczFormal.Graph.nsq (F.q y) = b2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.p z) = c2 ∨ Erdos634.Draft.LaczFormal.Graph.nsq (F.q y) = c2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.p z) = b2)
```

`Erdos634.Draft.BeesonRF20.mace_core` in `lean/Erdos634/Draft/BeesonRF20J.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hall : ∀ (k : Fin 3), k = kA ∨ k = kB ∨ k = kG
  n1 : kA ≠ kB
  n2 : kA ≠ kG
  n3 : kB ≠ kG
  hab : a2 ≠ b2
  hac : a2 ≠ c2
  hlenA : ∀ (s : Erdos634.Draft.LaczFormal.Graph.AtV D Q), g s = kA → Erdos634.Draft.LaczFormal.Graph.nsq (F.p s) = b2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.q s) = c2 ∨ Erdos634.Draft.LaczFormal.Graph.nsq (F.p s) = c2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.q s) = b2
  hlenG : ∀ (s : Erdos634.Draft.LaczFormal.Graph.AtV D Q), g s = kG → Erdos634.Draft.LaczFormal.Graph.nsq (F.p s) = a2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.q s) = b2 ∨ Erdos634.Draft.LaczFormal.Graph.nsq (F.p s) = b2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.q s) = a2
  hnm : ∀ (y z : Erdos634.Draft.LaczFormal.Graph.AtV D Q), Erdos634.Draft.LaczFormal.Graph.Par (F.p z) (F.q y) → ¬(Erdos634.Draft.LaczFormal.Graph.nsq (F.q y) = a2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.p z) ≠ a2 ∨ Erdos634.Draft.LaczFormal.Graph.nsq (F.q y) ≠ a2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.p z) = a2)
  hA2 : {s | g s = kA}.card = 2
  hB2 : {s | g s = kB}.card = 2
  hG2 : {s | g s = kG}.card = 2
  hgu : g u = kG
  hgv : g v = kG
  hqu : Erdos634.Draft.LaczFormal.Graph.nsq (F.q u) = b2
  hpv : Erdos634.Draft.LaczFormal.Graph.nsq (F.p v) = b2
  hu : F.e t = Sum.inl u
  hv : F.e (t + 1) = Sum.inl v
conclusion:
  ∃ w1 w2 w3 w4, F.e (t + 2) = Sum.inl w1 ∧ F.e (t + 3) = Sum.inl w2 ∧ F.e (t + 4) = Sum.inl w3 ∧ F.e (t + 5) = Sum.inl w4 ∧ g w1 = kB ∧ g w2 = kA ∧ g w3 = kA ∧ g w4 = kB
```

`Erdos634.Draft.BeesonRF20.lemma16_pattern` in `lean/Erdos634/Draft/BeesonRF20K.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hperm : kB = kA + 1 ∧ kG = kA + 2 ∨ kB = kA + 2 ∧ kG = kA + 1
  hrel : 3 * Erdos634.BeesonMap22a.mA D kA + 2 * Erdos634.BeesonMap22a.mA D kB = Real.pi
  hirr : ¬∃ q, Erdos634.BeesonMap22a.mA D kA = ↑q * Real.pi
  ha : Erdos634.EdgeWordConversion.sideLen D 2 = Erdos634.Draft.BeesonRF20.sd D kA
  hno : Erdos634.Draft.BeesonL77.NoRelation D
  hT : Erdos634.Draft.BeesonRF20.RevArrowTail D kG (Erdos634.Draft.BeesonRF20.sd D kB) P Q σ i3 i4 m3 m4
  hNL : ∀ (U R : Erdos634.Geometry.Plane), Erdos634.Draft.BeesonL71.InternalSeg D.toDissection U R → Q ∉ openSegment ℝ U R
conclusion:
  Q ∈ interior D.target.carrier ∧ ∃ F g, (∀ (s : Erdos634.Draft.LaczFormal.Graph.AtV D.toDissection Q), (∃ k, (D.tile ↑s).pts k = Q) ∧ (D.tile ↑s).localAngle Q = Erdos634.BeesonMap22a.mA D (g s)) ∧ (({s | g s = kA}.card = 0 ∧ {s | g s = kB}.card = 1 ∧ {s | g s = kG}.card = 3 ∧ ∃ m y z, F.e m = Sum.inl y ∧ F.e (m + 1) = Sum.inl z ∧ (g y = kB ∧ g z = kG ∨ g y = kG ∧ g z = kB) ∧ (Erdos634.Draft.LaczFormal.Graph.nsq (F.q y) = Erdos634.Draft.BeesonRF20.sd D kB ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.p z) = Erdos634.Draft.BeesonRF20.sd D kG ^ 2 ∨ Erdos634.Draft.LaczFormal.Graph.nsq (F.q y) = Erdos634.Draft.BeesonRF20.sd D kG ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.p z) = Erdos634.Draft.BeesonRF20.sd D kB ^ 2)) ∨ {s | g s = kA}.card = 2 ∧ {s | g s = kB}.card = 2 ∧ {s | g s = kG}.card = 2 ∧ ∃ t w1 w2 w3 w4, F.e (t + 2) = Sum.inl w1 ∧ F.e (t + 3) = Sum.inl w2 ∧ F.e (t + 4) = Sum.inl w3 ∧ F.e (t + 5) = Sum.inl w4 ∧ g w1 = kB ∧ g w2 = kA ∧ g w3 = kA ∧ g w4 = kB)
```

### Theorem 2 (a graph-theoretic exclusion theorem)

* Entry `T-T2`. Status: NOT-FORMALIZED. Statement read: none recorded.
* Assumptions and limits: Not formalised as printed. beeson_thm2_skeleton is an abstract graph argument whose two geometric obligations are hypotheses.
* Witness: -

`Erdos634.BeesonGraph.beeson_thm2_skeleton` in `lean/Erdos634/BeesonThm2Graph.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  Γstep : ∀ (q : V), Erdos634.BeesonGraph.indeg L q ≤ Erdos634.BeesonGraph.outdeg L q
  Γexists : 0 < Erdos634.BeesonGraph.outdeg L E
  Γsouth : ∀ (p : V), (p, E) ∉ L
conclusion:
  False
```

`Erdos634.ExclusionCriterion.leg_exclusion_iff` in `lean/Erdos634/ExclusionCriterion.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  he : 0 < e
  hef : e < f
conclusion:
  e ^ 2 * (3 * f ^ 2 - e ^ 2) < f ^ 3 ↔ 3 * e ^ 2 ≤ f
```

### Lemma 21 (signs of two direction invariants on tile edges)

* Entry `T-L21`. Status: DONE-WITH-HYPOTHESIS. Statement read: none recorded.
* Assumptions and limits: Takes a direction code as data (hypothesis on its two functions) and proves the sign pattern in a form that is not word for word the printed one.
* Witness: `Erdos634.Draft.BeesonMap32a.theorem3_free_reflected_witness`
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.BeesonFan4.tile_vals` in `lean/Erdos634/Draft/BeesonFan4L21.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hrel : 3 * α + 2 * β = Real.pi
  hδ : δ = α + β
  hc : ∀ (u : Erdos634.Geometry.Dir) (n ε : ℤ), u.angle - b0 = n • ↑δ + ε • ↑Real.pi → c.n u = n ∧ c.e u = ε % 2
  hσ : ∀ (k : Fin 3), T.angleAt k = ![α, β, Real.pi - α - β] (σ k) ∧ T.oppLen k = L (σ k)
  hrep : ∃ n ε, (T.leftUnit 0).angle - b0 = n • ↑δ + ε • ↑Real.pi
conclusion:
  ∃ n ε, T.flux c.Phi1 = ↑(Erdos634.BeesonCol6.sg ε) * (L 0 + L 1 + L 2) ∧ T.flux c.Phi2 = ↑(Erdos634.BeesonCol6.sg (n + ε)) * (L 0 - L 1 - L 2)
```

`Erdos634.BeesonFan4.mkCode` in `lean/Erdos634/Draft/BeesonFan4Code.lean` (def; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hinj : Erdos634.BeesonFan4.Inj δ
conclusion:
  Erdos634.Draft.BeesonMap29a.DirCode
```

### Theorem 3 (invariants of a tiling)

* Entry `T-T3`. Status: DONE. Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: `Erdos634.BeesonFan4.theorem3_free_witness`; `Erdos634.Draft.BeesonMap32a.theorem3_free_reflected_witness`
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.BeesonMap32b.theorem3_printed` in `lean/Erdos634/Draft/BeesonMap32b.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hrel : 3 * α + 2 * β = Real.pi
  h : D.model.ThreeAlphaData α β a b c
  hns : ¬Erdos634.BeesonColoring.Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) α β (2 * α + β)
conclusion:
  ∃ c' M1 M2, |M1| ≤ ↑N ∧ |M2| ≤ ↑N ∧ 2 ∣ M1 - ↑N ∧ 2 ∣ M2 - ↑N ∧ D.target.flux c'.Phi1 = ↑M1 * (a + b + c) ∧ D.target.flux c'.Phi2 = ↑M2 * (a - b - c)
```

`Erdos634.BeesonFan4.theorem3_free` in `lean/Erdos634/Draft/BeesonFan4L21.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hrel : 3 * α + 2 * β = Real.pi
  hδ : δ = α + β
  hm0 : Erdos634.BeesonMap22a.mA D 0 = α
  hm1 : Erdos634.BeesonMap22a.mA D 1 = β
  hinj : Erdos634.BeesonFan4.Inj δ
conclusion:
  ∃ c M1 M2, |M1| ≤ ↑N ∧ |M2| ≤ ↑N ∧ 2 ∣ M1 - ↑N ∧ 2 ∣ M2 - ↑N ∧ D.target.flux c.Phi1 = ↑M1 * (D.model.oppLen 0 + D.model.oppLen 1 + D.model.oppLen 2) ∧ D.target.flux c.Phi2 = ↑M2 * (D.model.oppLen 0 - D.model.oppLen 1 - D.model.oppLen 2)
```

### Lemma 23 (values of the invariants at the target sides)

* Entry `T-L23`. Status: DONE-WITH-HYPOTHESIS. Statement read: none recorded.
* Assumptions and limits: Stated for the direction code with a fixed base side; assumes the angle congruences at the other two corners.
* Witness: `Erdos634.BeesonFan4.lemma23_witness`; Limited: Only the first of the five rows of the table has a real instance.
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.BeesonFan4.side_vals` in `lean/Erdos634/Draft/BeesonFan4L23.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hinj : Erdos634.BeesonFan4.Inj δ
  hB : Real.pi - P.angleAt 1 = ↑mB * δ + ↑eB * Real.pi + 2 * Real.pi * ↑kB
  hC : Real.pi - P.angleAt 2 = ↑mC * δ + ↑eC * Real.pi + 2 * Real.pi * ↑kC
conclusion:
  ∃ c, c.Phi1 (P.leftUnit 0) = 1 ∧ c.Phi2 (P.leftUnit 0) = 1 ∧ c.Phi1 (P.leftUnit 1) = ↑(Erdos634.BeesonCol6.sg eB) ∧ c.Phi2 (P.leftUnit 1) = ↑(Erdos634.BeesonCol6.sg (mB + eB)) ∧ c.Phi1 (P.leftUnit 2) = ↑(Erdos634.BeesonCol6.sg (eB + eC)) ∧ c.Phi2 (P.leftUnit 2) = ↑(Erdos634.BeesonCol6.sg (mB + mC + (eB + eC)))
```

`Erdos634.BeesonFan4.lemma23_row1` in `lean/Erdos634/Draft/BeesonFan4L23.lean`: hypotheses not extracted, axioms not checked.

`Erdos634.BeesonFan4.lemma23_row2` in `lean/Erdos634/Draft/BeesonFan4L23.lean`: hypotheses not extracted, axioms not checked.

`Erdos634.BeesonFan4.lemma23_row3` in `lean/Erdos634/Draft/BeesonFan4L23.lean`: hypotheses not extracted, axioms not checked.

`Erdos634.BeesonFan4.lemma23_row4` in `lean/Erdos634/Draft/BeesonFan4L23.lean`: hypotheses not extracted, axioms not checked.

`Erdos634.BeesonFan4.lemma23_row5` in `lean/Erdos634/Draft/BeesonFan4L23.lean`: hypotheses not extracted, axioms not checked.

### Theorem 4 (invariant values for the five shapes)

* Entry `T-T4`. Status: DONE. Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: none recorded

`Erdos634.BeesonColoring.t4_M1` in `lean/Erdos634/Draft/BeesonT4M1.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hα : ¬∃ r, α = ↑r * Real.pi
  hrel : 3 * α + 2 * β = Real.pi
  h : D.model.ThreeAlphaData α β a b c
conclusion:
  (D.target.angleAt 0 = α ∧ D.target.angleAt 1 = α ∧ D.target.angleAt 2 = α + 2 * β → ∃ M, 0 < M ∧ ↑M = Erdos634.Geometry.A1Field.circD D.target / Erdos634.Geometry.A1Field.circD D.model * (a / c * (2 + a / c) / (1 + a / c))) ∧ (D.target.angleAt 0 = β ∧ D.target.angleAt 1 = β ∧ D.target.angleAt 2 = 3 * α → ∃ M, 0 < M ∧ ↑M = Erdos634.Geometry.A1Field.circD D.target / Erdos634.Geometry.A1Field.circD D.model * ((1 - a / c) * (1 + a / c) ^ 2)) ∧ (D.target.angleAt 0 = α + β ∧ D.target.angleAt 1 = α + β ∧ D.target.angleAt 2 = α → ∃ M, 0 < M ∧ ↑M = Erdos634.Geometry.A1Field.circD D.target / Erdos634.Geometry.A1Field.circD D.model * (1 / (1 + a / c))) ∧ (D.target.angleAt 0 = 2 * α ∧ D.target.angleAt 1 = α ∧ D.target.angleAt 2 = 2 * β → ∃ M, 0 < M ∧ ↑M = Erdos634.Geometry.A1Field.circD D.target / Erdos634.Geometry.A1Field.circD D.model * (a / c * (1 - a / c) * (2 + a / c))) ∧ (D.target.angleAt 0 = 2 * α ∧ D.target.angleAt 1 = β ∧ D.target.angleAt 2 = α + β → ∃ M, 0 < M ∧ ↑M = Erdos634.Geometry.A1Field.circD D.target / Erdos634.Geometry.A1Field.circD D.model * (a / c))
```

`Erdos634.BeesonColoring.t4_M2_T5` in `lean/Erdos634/Draft/BeesonT4M2T5.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hα : ¬∃ r, α = ↑r * Real.pi
  hrel : 3 * α + 2 * β = Real.pi
  h : D.model.ThreeAlphaData α β a b c
conclusion:
  (D.target.angleAt 0 = α ∧ D.target.angleAt 1 = α ∧ D.target.angleAt 2 = α + 2 * β → ∃ M1 M2, ↑M1 = Erdos634.Geometry.A1Field.circD D.target / Erdos634.Geometry.A1Field.circD D.model * (a / c * (2 + a / c) / (1 + a / c)) ∧ ↑M2 = -(Erdos634.Geometry.A1Field.circD D.target / Erdos634.Geometry.A1Field.circD D.model * (a / c * (2 - a / c) / (1 - a / c)))) ∧ (D.target.angleAt 0 = β ∧ D.target.angleAt 1 = β ∧ D.target.angleAt 2 = 3 * α → ∃ M1 M2, ↑M1 = Erdos634.Geometry.A1Field.circD D.target / Erdos634.Geometry.A1Field.circD D.model * ((1 - a / c) * (1 + a / c) ^ 2) ∧ ↑M2 = -(Erdos634.Geometry.A1Field.circD D.target / Erdos634.Geometry.A1Field.circD D.model * ((1 - a / c) ^ 2 * (1 + a / c))) ∧ a / c = (↑M1 + ↑M2) / (↑M1 - ↑M2) ∧ ∃ q, a / c = ↑q) ∧ (D.target.angleAt 0 = α + β ∧ D.target.angleAt 1 = α + β ∧ D.target.angleAt 2 = α → ∃ M1 M2, ↑M1 = Erdos634.Geometry.A1Field.circD D.target / Erdos634.Geometry.A1Field.circD D.model * (1 / (1 + a / c)) ∧ ↑M2 = -(Erdos634.Geometry.A1Field.circD D.target / Erdos634.Geometry.A1Field.circD D.model * (1 / (1 - a / c))) ∧ a / c = (↑M1 + ↑M2) / (↑M2 - ↑M1) ∧ ∃ q, a / c = ↑q)
```

`Erdos634.BeesonColoring.t4_M2_rows45` in `lean/Erdos634/Draft/BeesonT4Final.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hα : ¬∃ r, α = ↑r * Real.pi
  hrel : 3 * α + 2 * β = Real.pi
  h : D.model.ThreeAlphaData α β a b c
conclusion:
  (D.target.angleAt 0 = 2 * α ∧ D.target.angleAt 1 = α ∧ D.target.angleAt 2 = 2 * β → ∃ M1 M2, ↑M1 = Erdos634.Geometry.A1Field.circD D.target / Erdos634.Geometry.A1Field.circD D.model * (a / c * (1 - a / c) * (2 + a / c)) ∧ ↑M2 = -(Erdos634.Geometry.A1Field.circD D.target / Erdos634.Geometry.A1Field.circD D.model * (a / c * (2 - a / c) * (1 + a / c)))) ∧ (D.target.angleAt 0 = 2 * α ∧ D.target.angleAt 1 = β ∧ D.target.angleAt 2 = α + β → ∃ M1 M2, ↑M1 = Erdos634.Geometry.A1Field.circD D.target / Erdos634.Geometry.A1Field.circD D.model * (a / c) ∧ ↑M2 = Erdos634.Geometry.A1Field.circD D.target / Erdos634.Geometry.A1Field.circD D.model * (a / c))
```

`Erdos634.BeesonColoring.t4_final` in `lean/Erdos634/Draft/BeesonT4Final.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hα : ¬∃ r, α = ↑r * Real.pi
  hrel : 3 * α + 2 * β = Real.pi
  h : D.model.ThreeAlphaData α β a b c
conclusion:
  (D.target.angleAt 0 = α ∧ D.target.angleAt 1 = α ∧ D.target.angleAt 2 = α + 2 * β → ∃ M1 M2, ↑M1 = Erdos634.Geometry.A1Field.circD D.target / Erdos634.Geometry.A1Field.circD D.model * (a / c * (2 + a / c) / (1 + a / c)) ∧ ↑M2 = -(Erdos634.Geometry.A1Field.circD D.target / Erdos634.Geometry.A1Field.circD D.model * (a / c * (2 - a / c) / (1 - a / c))) ∧ M1 ≠ 0 ∧ M2 ≠ 0) ∧ (D.target.angleAt 0 = β ∧ D.target.angleAt 1 = β ∧ D.target.angleAt 2 = 3 * α → ∃ M1 M2, ↑M1 = Erdos634.Geometry.A1Field.circD D.target / Erdos634.Geometry.A1Field.circD D.model * ((1 - a / c) * (1 + a / c) ^ 2) ∧ ↑M2 = -(Erdos634.Geometry.A1Field.circD D.target / Erdos634.Geometry.A1Field.circD D.model * ((1 - a / c) ^ 2 * (1 + a / c))) ∧ M1 ≠ 0 ∧ M2 ≠ 0) ∧ (D.target.angleAt 0 = α + β ∧ D.target.angleAt 1 = α + β ∧ D.target.angleAt 2 = α → ∃ M1 M2, ↑M1 = Erdos634.Geometry.A1Field.circD D.target / Erdos634.Geometry.A1Field.circD D.model * (1 / (1 + a / c)) ∧ ↑M2 = -(Erdos634.Geometry.A1Field.circD D.target / Erdos634.Geometry.A1Field.circD D.model * (1 / (1 - a / c))) ∧ M1 ≠ 0 ∧ M2 ≠ 0) ∧ (D.target.angleAt 0 = 2 * α ∧ D.target.angleAt 1 = α ∧ D.target.angleAt 2 = 2 * β → ∃ M1 M2, ↑M1 = Erdos634.Geometry.A1Field.circD D.target / Erdos634.Geometry.A1Field.circD D.model * (a / c * (1 - a / c) * (2 + a / c)) ∧ ↑M2 = -(Erdos634.Geometry.A1Field.circD D.target / Erdos634.Geometry.A1Field.circD D.model * (a / c * (2 - a / c) * (1 + a / c))) ∧ M1 ≠ 0 ∧ M2 ≠ 0) ∧ (D.target.angleAt 0 = 2 * α ∧ D.target.angleAt 1 = β ∧ D.target.angleAt 2 = α + β → ∃ M1 M2, ↑M1 = Erdos634.Geometry.A1Field.circD D.target / Erdos634.Geometry.A1Field.circD D.model * (a / c) ∧ ↑M2 = Erdos634.Geometry.A1Field.circD D.target / Erdos634.Geometry.A1Field.circD D.model * (a / c) ∧ M1 ≠ 0 ∧ M2 ≠ 0 ∧ Erdos634.Geometry.A1Field.circD D.target / Erdos634.Geometry.A1Field.circD D.model = ↑M1 / (a / c))
```

### Lemma 25 (boundary formula)

* Entry `T-L25`. Status: PARTIAL. Statement read: none recorded (the record marks it unaudited).
* Assumptions and limits: Partial: the per-tile identity from Lemma 21 is the explicit hypothesis of lemma25_maxseg.
* Witness: `Erdos634.Draft.BeesonRF19.lemma25_witness` (not checked); Limited: Witnessed only with the zero weight function.
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.BeesonRF23.lemma25_maxseg` in `lean/Erdos634/Draft/BeesonRF23D.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hodd : ∀ (d : Erdos634.Geometry.Dir), f d.neg = -f d
  h : ∀ (i : Fin N), ∑ k, f (D.eDir (i, k)) • Erdos634.Draft.BeesonRF19.ev D.toDissection (dist (D.model.pts 1) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 1)) (i, k) = m i • w0
conclusion:
  (∀ (S : Set Erdos634.Geometry.Plane) (d : Erdos634.Geometry.Dir), Erdos634.Draft.BeesonRF19.dotv (dist (D.model.pts 1) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 1)) (Erdos634.Draft.BeesonRF23.VS D.toDissection (Erdos634.Draft.BeesonRF19.ev D.toDissection (dist (D.model.pts 1) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 1))) S d - Erdos634.Draft.BeesonRF23.VS D.toDissection (Erdos634.Draft.BeesonRF19.ev D.toDissection (dist (D.model.pts 1) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 1))) S d.neg) = 0) ∧ ∃ dS, (∑ i, m i) • w0 = ∑ j, f (D.target.leftUnit j) • ∑ e ∈ D.sideEdges j, Erdos634.Draft.BeesonRF19.ev D.toDissection (dist (D.model.pts 1) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 1)) e + ∑ S ∈ Finset.image (Erdos634.Draft.BeesonRF23.msOf D.toDissection) Finset.univ, f (dS S) • (Erdos634.Draft.BeesonRF23.VS D.toDissection (Erdos634.Draft.BeesonRF19.ev D.toDissection (dist (D.model.pts 1) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 1))) S (dS S) - Erdos634.Draft.BeesonRF23.VS D.toDissection (Erdos634.Draft.BeesonRF19.ev D.toDissection (dist (D.model.pts 1) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 1))) S (dS S).neg)
```

`Erdos634.Draft.BeesonRF23.interior_sum_by_segment` in `lean/Erdos634/Draft/BeesonRF23D.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hodd : ∀ (d : Erdos634.Geometry.Dir), f d.neg = -f d
conclusion:
  ∃ dS, ∑ e ∈ D.intEdges, f (D.eDir e) • v e = ∑ S ∈ Finset.image (Erdos634.Draft.BeesonRF23.msOf D) Finset.univ, f (dS S) • (Erdos634.Draft.BeesonRF23.VS D v S (dS S) - Erdos634.Draft.BeesonRF23.VS D v S (dS S).neg)
```

`Erdos634.Draft.BeesonRF23.class_balance` in `lean/Erdos634/Draft/BeesonRF23D.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  ∑ e ∈ Erdos634.Draft.BeesonRF23.ICd D S d, D.eLen e = ∑ e ∈ Erdos634.Draft.BeesonRF23.ICd D S d.neg, D.eLen e
```

`Erdos634.Draft.BeesonRF23.eDir_par` in `lean/Erdos634/Draft/BeesonRF23D.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  h : Erdos634.Draft.BeesonRF23.msOf D e' = Erdos634.Draft.BeesonRF23.msOf D e
conclusion:
  D.eDir e' = D.eDir e ∨ D.eDir e' = (D.eDir e).neg
```

### Lemma 28 (the quadratic parameter kappa)

* Entry `T-L28`. Status: DONE-WITH-HYPOTHESIS. Statement read: none recorded.
* Assumptions and limits: Algebraic identities for the five cases, each from the corresponding row of Theorem 4 given as a hypothesis.
* Witness: `Erdos634.BeesonCol6.lemma28_rows_wit`

`Erdos634.BeesonCol6.lemma28_props` in `lean/Erdos634/Draft/BeesonCol6Alg.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  h0 : 0 < s
  h1 : s < 1
  hκ : κ = s / (2 - s ^ 2)
conclusion:
  0 < κ ∧ κ < 1 ∧ s = κ * (2 - s ^ 2) ∧ κ ^ 2 * s ^ 4 - (4 * κ ^ 2 + 1) * s ^ 2 + 4 * κ ^ 2 = 0
```

`Erdos634.BeesonCol6.lemma28_rows_agree` in `lean/Erdos634/Draft/BeesonCol6Alg.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hM1 : M1 ≠ 0
  h0 : 0 < s
  h1 : s < 1
  h : M1 * (s + (1 - s ^ 2) + 1) = M2 * (s - (1 - s ^ 2) - 1)
conclusion:
  M2 - M1 ≠ 0 ∧ Erdos634.BeesonCol6.kap M1 M2 = s / (2 - s ^ 2)
```

`Erdos634.BeesonCol6.lemma28_shape1` in `lean/Erdos634/Draft/BeesonCol6Alg.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  Λ * s - Λ * s = 0
```

`Erdos634.BeesonCol6.lemma28_shape2` in `lean/Erdos634/Draft/BeesonCol6Alg.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hΛ : Λ ≠ 0
  h0 : 0 < s
  h1 : s < 1
conclusion:
  -Λ * (1 - s) ^ 2 * (1 + s) - Λ * (1 - s) * (1 + s) ^ 2 ≠ 0 ∧ Erdos634.BeesonCol6.kap (Λ * (1 - s) * (1 + s) ^ 2) (-Λ * (1 - s) ^ 2 * (1 + s)) = -s
```

`Erdos634.BeesonCol6.lemma28_shape3` in `lean/Erdos634/Draft/BeesonCol6Alg.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hΛ : Λ ≠ 0
  h0 : 0 < s
  h1 : s < 1
conclusion:
  -Λ / (1 - s) - Λ / (1 + s) ≠ 0 ∧ Erdos634.BeesonCol6.kap (Λ / (1 + s)) (-Λ / (1 - s)) = s
```

`Erdos634.BeesonCol6.lemma28_shape4` in `lean/Erdos634/Draft/BeesonCol6Alg.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hΛ : Λ ≠ 0
  h0 : 0 < s
  h1 : s < 1
conclusion:
  -Λ * s * (2 - s) / (1 - s) - Λ * s * (2 + s) / (1 + s) ≠ 0 ∧ Erdos634.BeesonCol6.kap (Λ * s * (2 + s) / (1 + s)) (-Λ * s * (2 - s) / (1 - s)) = s / (2 - s ^ 2)
```

`Erdos634.BeesonCol6.lemma28_shape5` in `lean/Erdos634/Draft/BeesonCol6Alg.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hΛ : Λ ≠ 0
  h0 : 0 < s
  h1 : s < 1
conclusion:
  -Λ * s * (2 - s) * (1 + s) - Λ * s * (1 - s) * (2 + s) ≠ 0 ∧ Erdos634.BeesonCol6.kap (Λ * s * (1 - s) * (2 + s)) (-Λ * s * (2 - s) * (1 + s)) = s / (2 - s ^ 2)
```

### Theorem 5

* Entry `T-T5`. Status: DONE. Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: Limited: Records: a witness for one row of the statement; no joint witness for all rows.

`Erdos634.BeesonColoring.t4_M2_T5` in `lean/Erdos634/Draft/BeesonT4M2T5.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hα : ¬∃ r, α = ↑r * Real.pi
  hrel : 3 * α + 2 * β = Real.pi
  h : D.model.ThreeAlphaData α β a b c
conclusion:
  (D.target.angleAt 0 = α ∧ D.target.angleAt 1 = α ∧ D.target.angleAt 2 = α + 2 * β → ∃ M1 M2, ↑M1 = Erdos634.Geometry.A1Field.circD D.target / Erdos634.Geometry.A1Field.circD D.model * (a / c * (2 + a / c) / (1 + a / c)) ∧ ↑M2 = -(Erdos634.Geometry.A1Field.circD D.target / Erdos634.Geometry.A1Field.circD D.model * (a / c * (2 - a / c) / (1 - a / c)))) ∧ (D.target.angleAt 0 = β ∧ D.target.angleAt 1 = β ∧ D.target.angleAt 2 = 3 * α → ∃ M1 M2, ↑M1 = Erdos634.Geometry.A1Field.circD D.target / Erdos634.Geometry.A1Field.circD D.model * ((1 - a / c) * (1 + a / c) ^ 2) ∧ ↑M2 = -(Erdos634.Geometry.A1Field.circD D.target / Erdos634.Geometry.A1Field.circD D.model * ((1 - a / c) ^ 2 * (1 + a / c))) ∧ a / c = (↑M1 + ↑M2) / (↑M1 - ↑M2) ∧ ∃ q, a / c = ↑q) ∧ (D.target.angleAt 0 = α + β ∧ D.target.angleAt 1 = α + β ∧ D.target.angleAt 2 = α → ∃ M1 M2, ↑M1 = Erdos634.Geometry.A1Field.circD D.target / Erdos634.Geometry.A1Field.circD D.model * (1 / (1 + a / c)) ∧ ↑M2 = -(Erdos634.Geometry.A1Field.circD D.target / Erdos634.Geometry.A1Field.circD D.model * (1 / (1 - a / c))) ∧ a / c = (↑M1 + ↑M2) / (↑M2 - ↑M1) ∧ ∃ q, a / c = ↑q)
```

### Theorem 6

* Entry `T-T6`. Status: DONE. Statement read: internal read recorded.
* Assumptions and limits: Records 2026-12-10: t6 assumes alpha not in Q pi where the paper assumes that ABC is not similar to the tile (Lemma 1 supplies it; the composed statement is not written); one fixed vertex order. rat_of_kappa is the last algebra step only.
* Witness: none recorded

`Erdos634.BeesonColoring.rat_of_kappa` [auxiliary: helper, ingredient or statement definition; not the printed statement] in `lean/Erdos634/Draft/BeesonT6.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hne : ↑M2 - ↑M1 ≠ 0
  hk : s * (↑M2 - ↑M1) = (↑M1 + ↑M2) * (2 - s ^ 2)
  hq : ∃ q2, ↑q2 = s ^ 2
conclusion:
  ∃ q, ↑q = s
```

`Erdos634.BeesonColoring.t6` in `lean/Erdos634/Draft/BeesonT6.lean`: hypotheses not extracted, axioms not checked.

### Theorem 7

* Entry `T-T7`. Status: DONE. Statement read: internal read recorded.
* Assumptions and limits: Records 2026-12-10: triquad_dis gives s = M/K and M^2 + N = 2K^2; the printed identity N s^2 = M^2 (2 - s^2) follows by one algebra step that is not stated in Lean. thm7_alg assumes its conclusion in rearranged form.
* Witness: none recorded
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.BeesonRow2.thm7_alg` [auxiliary: helper, ingredient or statement definition; not the printed statement] in `lean/Erdos634/Draft/BeesonRow2Arith.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hs0 : 0 < s
  hs1 : s < 1
  hM : M ≠ 0
  h : N * s ^ 2 = M ^ 2 * (2 - s ^ 2)
conclusion:
  s ^ 2 * (N + M ^ 2) = 2 * M ^ 2 ∧ s ^ 2 = 2 * M ^ 2 / (N + M ^ 2) ∧ M ^ 2 < N
```

`Erdos634.Draft.BeesonMap28b.triquad_dis` in `lean/Erdos634/Draft/BeesonMap28b.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hrel : 3 * α + 2 * β = Real.pi
  hd : D.model.ThreeAlphaData α β a b c
  hP0 : D.target.angleAt 0 = 2 * α
  hP1 : D.target.angleAt 1 = β
  hP2 : D.target.angleAt 2 = α + β
  hns : ¬Erdos634.BeesonColoring.Triple3 (2 * α) β (α + β) α β (2 * α + β)
conclusion:
  ∃ M K, 0 < M ∧ 0 < K ∧ M ^ 2 < N ∧ M ^ 2 + N = 2 * K ^ 2 ∧ 2 * Real.sin (α / 2) = ↑M / ↑K ∧ ↑K * a = ↑M * c ∧ ↑K ^ 2 * b = c * (↑K ^ 2 - ↑M ^ 2) ∧ D.target.oppLen 2 = ↑K * c ∧ D.target.oppLen 1 = ↑K * b ∧ D.target.oppLen 0 = ↑M * (b + c) ∧ (D.target.oppLen 0 = ↑K * ((2 - (2 * Real.sin (α / 2)) ^ 2) * a) ∧ D.target.oppLen 1 = ↑K * b ∧ D.target.oppLen 2 = ↑K * c) ∧ (∃ lam, 0 < lam ∧ a = lam * ↑M ∧ b = lam * (↑N / ↑K - ↑K) ∧ c = lam * ↑K ∧ D.target.oppLen 0 = lam * (↑M * ↑N / ↑K) ∧ D.target.oppLen 1 = lam * (↑N - ↑K ^ 2) ∧ D.target.oppLen 2 = lam * ↑K ^ 2) ∧ ∃ j m k, IsCoprime m k ∧ 0 < j ∧ 0 < m ∧ 0 < k ∧ ↑M = j * m ∧ ↑K = j * k ∧ ↑N = j ^ 2 * (2 * k ^ 2 - m ^ 2) ∧ (↑K ∣ ↑M ^ 2 ↔ k ∣ j)
```

### Theorem 8

* Entry `T-T8`. Status: DONE. Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: `Erdos634.Draft.BeesonMap28a.t10_witness`; `Erdos634.Draft.BeesonMap28a.t10_dis_applied`
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.BeesonMap27c.t10_dis` in `lean/Erdos634/Draft/BeesonMap27c.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hrel : 3 * α + 2 * β = Real.pi
  hd : D.model.ThreeAlphaData α β a b c
  hP0 : D.target.angleAt 0 = 2 * α
  hP1 : D.target.angleAt 1 = β
  hP2 : D.target.angleAt 2 = α + β
  hns : ¬Erdos634.BeesonColoring.Triple3 (2 * α) β (α + β) α β (2 * α + β)
conclusion:
  (∃ s, a = ↑s * c ∧ b = (1 - ↑s ^ 2) * c) ∧ ∃ M K, 0 < M ∧ ↑M * (a + b + c) = D.target.oppLen 0 - D.target.oppLen 1 + D.target.oppLen 2 ∧ M ^ 2 < N ∧ M ^ 2 + N = 2 * K ^ 2 ∧ 0 < K ∧ 2 * Real.sin (α / 2) = ↑M / ↑K ∧ (∃ sq t, Squarefree sq ∧ N = sq * t ^ 2 ∧ ∀ (p : ℕ), Nat.Prime p → p ∣ sq → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 7) ∧ IsSquare (2 * (N + M ^ 2))
```

### Theorem 9

* Entry `T-T9`. Status: DONE. Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: `Erdos634.Draft.BeesonMap27b.t9_wit`
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.BeesonMap27b.t9` in `lean/Erdos634/Draft/BeesonMap27b.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hrel : 3 * α + 2 * β = Real.pi
  hd : D.model.ThreeAlphaData α β a b c
  hns : ¬Erdos634.BeesonColoring.Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) α β (2 * α + β)
conclusion:
  ∃ s, a = ↑s * c ∧ b = (1 - ↑s ^ 2) * c
```

### Lemma 30 (tile vertices lie on a lattice)

* Entry `T-L30`. Status: DONE-WITH-HYPOTHESIS. Statement read: none recorded.
* Assumptions and limits: Assumes the tile is scalene (to derive the congruence condition). The combined one-line statement is not written; apply lemma30_lattice with cong_of_congruent and sep_of_congruent.
* Witness: none recorded

`Erdos634.BeesonCol6.lemma30_lattice` in `lean/Erdos634/Draft/BeesonCol6Step.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hc : Erdos634.BeesonCol6.Cong M v
  hs : Erdos634.BeesonCol6.Sep v
conclusion:
  ∃ O e1 e2, Erdos634.BeesonCol6.cr e1 e2 ≠ 0 ∧ ∀ (T : ι), Erdos634.BeesonCol6.ReachIn v C T0 T → ∀ (p : Fin 3), ∃ m n, v T p = O + ↑m • e1 + ↑n • e2
```

`Erdos634.BeesonSepCong.cong_of_congruent` in `lean/Erdos634/Draft/BeesonSepCong.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  h : Erdos634.BeesonSepCong.ScaleneTri D.model
conclusion:
  Erdos634.BeesonCol6.Cong (Erdos634.BeesonSepCong.modelOf D.model h) (Erdos634.BeesonSepCong.vrel D)
definition:
  Erdos634.BeesonCol6.Cong := fun {ι} M v => ∀ (i : ι) (p q : Fin 3), Erdos634.BeesonCol6.sq (v i p - v i q) = Erdos634.BeesonCol6.sq (M.P p - M.P q)
```

`Erdos634.BeesonSepCong.sep_of_congruent` in `lean/Erdos634/Draft/BeesonSepCong.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  Erdos634.BeesonCol6.Sep (Erdos634.BeesonSepCong.vrel D)
definition:
  Erdos634.BeesonCol6.Sep := fun {ι} v => ∀ (i j : ι) (p q p' q' r r' : Fin 3), i ≠ j → p ≠ q → p ≠ r → q ≠ r → p' ≠ q' → p' ≠ r' → q' ≠ r' → v i p = v j p' → v i q = v j q' → Erdos634.BeesonCol6.cr (v i q - v i p) (v i r - v i p) * Erdos634.BeesonCol6.cr (v i q - v i p) (v j r' - v i p) < 0
```

### Theorem 10

* Entry `T-T10`. Status: DONE. Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: `Erdos634.Draft.BeesonMap28a.t10_witness`
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.BeesonMap27c.t10_dis` in `lean/Erdos634/Draft/BeesonMap27c.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hrel : 3 * α + 2 * β = Real.pi
  hd : D.model.ThreeAlphaData α β a b c
  hP0 : D.target.angleAt 0 = 2 * α
  hP1 : D.target.angleAt 1 = β
  hP2 : D.target.angleAt 2 = α + β
  hns : ¬Erdos634.BeesonColoring.Triple3 (2 * α) β (α + β) α β (2 * α + β)
conclusion:
  (∃ s, a = ↑s * c ∧ b = (1 - ↑s ^ 2) * c) ∧ ∃ M K, 0 < M ∧ ↑M * (a + b + c) = D.target.oppLen 0 - D.target.oppLen 1 + D.target.oppLen 2 ∧ M ^ 2 < N ∧ M ^ 2 + N = 2 * K ^ 2 ∧ 0 < K ∧ 2 * Real.sin (α / 2) = ↑M / ↑K ∧ (∃ sq t, Squarefree sq ∧ N = sq * t ^ 2 ∧ ∀ (p : ℕ), Nat.Prime p → p ∣ sq → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 7) ∧ IsSquare (2 * (N + M ^ 2))
```

### Lemma 34 (a bound on one edge count)

* Entry `T-L34`. Status: DONE-WITH-HYPOTHESIS. Statement read: none recorded.
* Assumptions and limits: Only the arithmetic inequality: assumes 0<b, 0<f, 0<c and the side equation. The geometric facts that give f>0 are not proved.
* Witness: No full witness recorded: No real tiling satisfying the geometric hypotheses is known.

`Erdos634.Draft.BeesonRow4B.l34` in `lean/Erdos634/Draft/BeesonRow4B.lean` (theorem; axioms: Quot.sound, propext)

```text
hypotheses:
  hb : 0 < b
  hf : 0 < f
  hc : 0 < c
  h : μ * b = g * a + n * b + f * c
conclusion:
  n < μ
```

### Lemma 37 (divisibility of matrix entries)

* Entry `T-L37`. Status: DONE-WITH-HYPOTHESIS. Statement read: none recorded.
* Assumptions and limits: Arithmetic statement; the side decompositions of the target are hypotheses.
* Witness: `Erdos634.BeesonCol3Dmat.l37_wit`

`Erdos634.BeesonCol3Dmat.l37` in `lean/Erdos634/Draft/BeesonCol3Dmat.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hcop : IsCoprime m k
  ha : a = k * m
  hb : b = k ^ 2 - m ^ 2
  hc : c = k ^ 2
  hX : X = j * m * (b + c)
  hY : Y = j * k * b
  hZ : Z = j * k * c
  h2 : Y = g * a + n * b + f * c
  h3 : Z = g' * a + l * b + f' * c
  h1 : X = e * a + d * b + f'' * c
conclusion:
  k ∣ n ∧ k ∣ l ∧ d ≡ j * m [ZMOD k]
```

### Corollary 3

* Entry `T-C3`. Status: DONE-WITH-HYPOTHESIS. Statement read: internal read recorded.
* Assumptions and limits: Records 2026-12-10: the Lean statement is the final arithmetic step only. It assumes n = kt (Lemma 37) and n < jk (Lemma 34), whose own entries carry extra hypotheses; n is not tied to the b edges on side AC.
* Witness: none recorded

`Erdos634.BeesonRow2.cor3` in `lean/Erdos634/Draft/BeesonRow2Arith.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hk : 0 < k
  hn : n = k * t
  hlt : n < j * k
conclusion:
  t < j ∧ (j = 1 → n = 0)
```

### Lemma 38 (side decomposition, one isosceles shape)

* Entry `T-L38`. Status: DONE-WITH-HYPOTHESIS. Statement read: none recorded.
* Assumptions and limits: Assumes NotSingleEdge, a non-divisibility condition on the sides, the ordering a<b<c of the model sides and stated target corner angles.
* Witness: `Erdos634.Draft.BeesonFan10.lemma38_hyps_witness`; `Erdos634.Draft.BeesonFan10.lemma38_applies_on_28`; Limited: Settled 2026-12-10 (internal records): the witnesses lemma38_hyps_witness and lemma38_applies_on_28 apply the theorem to a 28-tile tiling; the older record "no witness" is superseded. Not re-checked in Lean for this release.
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.BeesonFan9.lemma38_geom` in `lean/Erdos634/Draft/BeesonFan9Geom.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hN : 0 < N
  h3 : 3 * Erdos634.BeesonMap22a.mA D 0 + 2 * Erdos634.BeesonMap22a.mA D 1 = Real.pi
  H1 : ¬∃ r, Erdos634.BeesonMap22a.mA D 0 = ↑r * Real.pi
  hshape : ∀ (j : Fin 3), Erdos634.Geometry.cornerAngle (D.target.pts (j + 1)) (D.target.pts j) (D.target.pts (j + 2)) = 2 * Erdos634.BeesonMap22a.mA D 0 ∨ Erdos634.Geometry.cornerAngle (D.target.pts (j + 1)) (D.target.pts j) (D.target.pts (j + 2)) = Erdos634.BeesonMap22a.mA D 1 ∨ Erdos634.Geometry.cornerAngle (D.target.pts (j + 1)) (D.target.pts j) (D.target.pts (j + 2)) = Erdos634.BeesonMap22a.mA D 0 + Erdos634.BeesonMap22a.mA D 1
  hv5 : Erdos634.Draft.BeesonFan.NotSingleEdge D.toDissection s
  hiv : (¬∃ n, dist (D.model.pts 0) (D.model.pts 2) = ↑n * dist (D.model.pts 1) (D.model.pts 2)) ∧ ¬∃ n, dist (D.model.pts 1) (D.model.pts 2) = ↑n * dist (D.model.pts 0) (D.model.pts 2)
  hab : dist (D.model.pts 1) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 2)
  hbc : dist (D.model.pts 0) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 1)
conclusion:
  ∃ p q r, 2 ≤ r ∧ dist (D.target.pts s) (D.target.pts (s + 1)) = ↑p * dist (D.model.pts 1) (D.model.pts 2) + ↑q * dist (D.model.pts 0) (D.model.pts 2) + ↑r * dist (D.model.pts 0) (D.model.pts 1)
```

### Theorem 11

* Entry `T-T11`. Status: DONE. Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: none recorded
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.BeesonThm11.beeson_thm11` in `lean/Erdos634/Draft/BeesonThm11.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hM : 0 < M
  h : M ^ 2 + N = 2 * K ^ 2
  hlt : M ^ 2 < N
  hdiv : K ∣ N
conclusion:
  ∃ D, Erdos634.Draft.FDBBaseBetaE1.HasSides D.target (↑N - ↑K ^ 2) (↑M * ↑N / ↑K) (↑K ^ 2) ∧ Erdos634.Draft.FDBBaseBetaE1.HasSides D.model (↑M) (↑N / ↑K - ↑K) ↑K
```

### Theorem 12

* Entry `T-T12`. Status: DONE. Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: `Erdos634.BeesonMap19d.thm12_wit`
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.BeesonMap19d.thm12` in `lean/Erdos634/Draft/BeesonMap19d.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hM : 0 < M
  hMK : M < K
conclusion:
  ∃ N0, N0 + M ^ 2 = 2 * K ^ 2 ∧ ∃ D, Erdos634.Draft.FDBBaseBetaE1.HasSides D.target (↑K ^ 2 * (↑K ^ 2 - ↑M ^ 2)) (↑K * ↑M * ↑N0) (↑K ^ 4) ∧ Erdos634.Draft.FDBBaseBetaE1.HasSides D.model (↑K * ↑M) (↑K ^ 2 - ↑M ^ 2) (↑K ^ 2)
```

### Theorem 13

* Entry `T-T13`. Status: DONE. Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: `Erdos634.BeesonColoring.W77.thm13_at_77`

`Erdos634.BeesonColoring.thm13` in `lean/Erdos634/Draft/BeesonColoringThm13.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hα : ¬∃ r, α = ↑r * Real.pi
  hrel : 3 * α + 2 * β = Real.pi
  h : D.model.ThreeAlphaData α β a b c
  hP0 : D.target.angleAt 0 = 2 * α
  hP1 : D.target.angleAt 1 = α
  hP2 : D.target.angleAt 2 = 2 * β
conclusion:
  ∃ M s, 0 < M ∧ ↑s = a / c ∧ ↑s = 2 * Real.sin (α / 2) ∧ b = (1 - ↑s ^ 2) * c ∧ 0 < s ∧ s < 1 ∧ ↑N * ((1 - s) ^ 2 * (2 + s) ^ 2) = ↑M ^ 2 * ((2 - s ^ 2) * (3 - s ^ 2)) ∧ ↑N / ↑M ^ 2 = (2 - s ^ 2) * (3 - s ^ 2) / ((1 - s) ^ 2 * (2 + s) ^ 2)
```

### Theorem 14

* Entry `T-T14`. Status: DONE. Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: none recorded

`Erdos634.BeesonT14General.beeson_thm14` in `lean/Erdos634/Draft/BeesonT14General.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  ha : 0 < a
  hb : 0 < b
  hj : 0 < j
  hr0 : 0 < r
  h : a * a + c * b = c * c
  hr : (j * a + r) * a = j * c * b
conclusion:
  ∃ T x0 y0 x1 y1 x2 y2, ∃ (_ : 0 < Erdos634.CertCoord.det3 x0 y0 x1 y1 x2 y2), dist (T.pts 0) (T.pts 1) ^ 2 = ↑c ^ 2 ∧ dist (T.pts 0) (T.pts 2) ^ 2 = ↑b ^ 2 ∧ dist (T.pts 1) (T.pts 2) ^ 2 = ↑a ^ 2 ∧ (x1 - x0) ^ 2 + (y1 - y0) ^ 2 = ↑(j * c ^ 2) ^ 2 ∧ (x2 - x0) ^ 2 + (y2 - y0) ^ 2 = ↑(j * b * (b + 2 * c)) ^ 2 ∧ (x2 - x1) ^ 2 + (y2 - y1) ^ 2 = ↑(j * c * (b + c)) ^ 2 ∧ Erdos634.ZhangPara.Dis T (Erdos634.ZhangSporadic.TriSet x0 y0 x1 y1 x2 y2) (3 * (j * c) ^ 2 + (j * b) ^ 2 + (j * a) ^ 2 + 2 * r * (j * a))
```

### Theorem 15

* Entry `T-T15`. Status: DONE. Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: none recorded
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.BeesonMap19a.thm15_only_if_ns` in `lean/Erdos634/Draft/BeesonMap19a.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hk : 0 < k
  hrel : 3 * α + 2 * β = Real.pi
  h : D.model.ThreeAlphaData α β (k * ↑a) (k * ↑b) (k * ↑c)
  hP0 : D.target.angleAt 0 = 2 * α
  hP1 : D.target.angleAt 1 = α
  hP2 : D.target.angleAt 2 = 2 * β
  hns : ¬Erdos634.BeesonColoring.Triple3 (2 * α) α (2 * β) α β (2 * α + β)
conclusion:
  0 < c ∧ 2 * Real.sin (α / 2) = ↑a / ↑c ∧ b * c = c ^ 2 - a ^ 2 ∧ c ∣ a ^ 2 ∧ ∃ M, 0 < M ∧ ↑N * (b + c - a) ^ 2 = (b + c) * (b + 2 * c) * M ^ 2
```

`Erdos634.Draft.BeesonMap19a.nonsim_of_irr` [auxiliary: helper, ingredient or statement definition; not the printed statement] in `lean/Erdos634/Draft/BeesonMap19a.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hrel : 3 * α + 2 * β = Real.pi
  hα : ¬∃ r, α = ↑r * Real.pi
conclusion:
  ¬Erdos634.BeesonColoring.Triple3 (2 * α) α (2 * β) α β (2 * α + β)
```

### Theorem 16

* Entry `T-T16`. Status: DONE. Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: `Erdos634.Draft.BeesonMap27a.t16_wit`
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.BeesonMap27a.t16` in `lean/Erdos634/Draft/BeesonMap27a.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hrel : 3 * α + 2 * β = Real.pi
  hm : D.model.ThreeAlphaData α β a b c
  hns : ¬Erdos634.BeesonColoring.Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) α β (2 * α + β)
  htgt : Erdos634.Draft.TheoremPConditional.TgtAngles D (2 * α) α (2 * β)
conclusion:
  ¬Nat.Prime N
```

`Erdos634.Draft.BeesonMap27a.rMinus4_eq_two` [auxiliary: helper, ingredient or statement definition; not the printed statement] in `lean/Erdos634/Draft/BeesonMap27a.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hNp : Nat.Prime N
  hirr : Erdos634.Draft.TheoremPConditional.IrrPi α
  hrel : 3 * α + 2 * β = Real.pi
  hmod : D.model.ThreeAlphaData α β a b c
  ha : a = ↑r * c
  htgt : Erdos634.Draft.TheoremPConditional.TgtAngles D (2 * α) α (2 * β)
conclusion:
  N = 2
```

`Erdos634.Draft.BeesonMap27a.no_two_tiling` [auxiliary: helper, ingredient or statement definition; not the printed statement] in `lean/Erdos634/Draft/BeesonMap27a.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hrel : 3 * α + 2 * β = Real.pi
  hm : D.model.ThreeAlphaData α β a b c
  hns : ¬Erdos634.BeesonColoring.Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) α β (2 * α + β)
conclusion:
  False
```

`Erdos634.Draft.BeesonMap27a.sum_vcount_alpha_le` [auxiliary: helper, ingredient or statement definition; not the printed statement] in `lean/Erdos634/Draft/BeesonMap27a.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hirr : Erdos634.Draft.TheoremPConditional.IrrPi α
  hrel : 3 * α + 2 * β = Real.pi
  hm : D.model.ThreeAlphaData α β a b c
conclusion:
  ∑ k, Erdos634.BeesonColoring.vcount D k α ≤ N
```

### Theorem 17 (algorithm for the second tiling equation)

* Entry `T-T17`. Status: DONE-WITH-HYPOTHESIS. Statement read: none recorded.
* Assumptions and limits: Two separate halves: a geometric theorem producing the equation (see its hypotheses) and a finite arithmetic search set shown sound and complete. They are not joined into one statement.
* Witness: none recorded

`Erdos634.BeesonColoring.second_tiling_eq` in `lean/Erdos634/Draft/BeesonT17Eq.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hα : ¬∃ r, α = ↑r * Real.pi
  hrel : 3 * α + 2 * β = Real.pi
  h : D.model.ThreeAlphaData α β a b c
  e0 : D.target.angleAt 0 = 2 * α
  e1 : D.target.angleAt 1 = α
  e2 : D.target.angleAt 2 = 2 * β
conclusion:
  ∃ M q, 0 < M ∧ ↑q = a / c ∧ 0 < a / c ∧ a / c < 1 ∧ ↑N * ((1 - a / c) ^ 2 * (2 + a / c) ^ 2) = ↑M ^ 2 * ((2 - (a / c) ^ 2) * (3 - (a / c) ^ 2))
```

`Erdos634.BeesonColoring.thm17Sol` in `lean/Erdos634/Draft/BeesonT17Alg.lean` (def; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  Finset (ℕ × ℕ × ℕ)
```

`Erdos634.BeesonColoring.thm17_alg_sound` in `lean/Erdos634/Draft/BeesonT17Alg.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  h : (M, e, f) ∈ Erdos634.BeesonColoring.thm17Sol N
conclusion:
  0 < M ∧ 0 < ↑e / ↑f ∧ ↑e / ↑f < 1 ∧ ↑N * ((1 - ↑e / ↑f) ^ 2 * (2 + ↑e / ↑f) ^ 2) = ↑M ^ 2 * ((2 - (↑e / ↑f) ^ 2) * (3 - (↑e / ↑f) ^ 2))
```

`Erdos634.BeesonColoring.thm17_den_dvd` in `lean/Erdos634/Draft/BeesonT17Alg.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  h : ↑N * ((1 - q) ^ 2 * (2 + q) ^ 2) = ↑M ^ 2 * ((2 - q ^ 2) * (3 - q ^ 2))
conclusion:
  ↑q.den ∣ N - M ^ 2
```

`Erdos634.BeesonColoring.thm17_num_dvd` in `lean/Erdos634/Draft/BeesonT17Alg.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  h : ↑N * ((1 - q) ^ 2 * (2 + q) ^ 2) = ↑M ^ 2 * ((2 - q ^ 2) * (3 - q ^ 2))
conclusion:
  q.num ∣ 4 * N - 6 * M ^ 2
```

### Theorem 18 (tiling equation, one isosceles shape)

* Entry `T-T18`. Status: PARTIAL. Statement read: none recorded.
* Assumptions and limits: Partial: a repaired arithmetic statement (no prime N under the listed equations and one inequality). Records: one step of the printed proof does not go through as written; the Lean statement is a repaired form, not the printed statement.
* Witness: none recorded

`Erdos634.BaseAlphaBeta.base_alphabeta_not_prime` in `lean/Erdos634/BaseAlphaBetaPrime.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hN : Nat.Prime N
  hM : 1 ≤ M
  hM2 : M ^ 2 < N
  hd : d = (N - M ^ 2).gcd (N + M ^ 2)
  hah0 : 1 ≤ ah
  hdg : d * g = N + M ^ 2
  hdah : d * ah = N - M ^ 2
  hbridge : (↑g - ↑M) * (↑g ^ 2 - ↑ah ^ 2) + 2 * ↑g ^ 2 ≤ ↑M * ↑ah * (↑g + ↑ah)
conclusion:
  False
```

### Theorem 19 (second form of the tiling equation)

* Entry `T-T19`. Status: DONE-WITH-HYPOTHESIS. Statement read: none recorded (the record marks it unaudited).
* Assumptions and limits: Takes the tiling equation N(m+k)^2 = M^2(3k^2-m^2) as a hypothesis.
* Witness: `Erdos634.Draft.BeesonMap19c.thm19_wit`

`Erdos634.Draft.BeesonMap19c.thm19_arith` in `lean/Erdos634/Draft/BeesonMap19c.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hm : 0 < m
  hmk : m < k
  hcop : m.Coprime k
  heq : ↑N * (↑m + ↑k) ^ 2 = M ^ 2 * (3 * ↑k ^ 2 - ↑m ^ 2)
conclusion:
  ↑(m + k) ∣ M ∧ ∃ j, ↑N = j ^ 2 * ↑(3 * k ^ 2 - m ^ 2) ∧ (Squarefree N → j.natAbs = 1)
```

### Theorem 20

* Entry `T-T20`. Status: DONE. Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: none recorded
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.BeesonThm20.beeson_thm20` in `lean/Erdos634/Draft/BeesonThm20.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  ha : 0 < a
  hac : a < c
  hcop : a.gcd (b.gcd c) = 1
  hdiv : c ∣ a ^ 2
  hb : b + a ^ 2 / c = c
  hj : 0 < j
conclusion:
  ∃ D, Erdos634.Draft.FDBBaseBetaE1.HasSides D.target (↑j * ↑c ^ 2) (↑j * ↑c ^ 2) (↑j * ↑a * (3 * ↑c ^ 2 - ↑a ^ 2) / ↑c) ∧ Erdos634.Draft.FDBBaseBetaE1.HasSides D.model ↑a ↑b ↑c
```

### Theorem 21

* Entry `T-T21`. Status: DONE. Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: none recorded

`Erdos634.BeesonColoring.thm21` in `lean/Erdos634/Draft/BeesonColoringThm21.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hα : ¬∃ r, α = ↑r * Real.pi
  hrel : 3 * α + 2 * β = Real.pi
  h : D.model.ThreeAlphaData α β a b c
  hP0 : D.target.angleAt 0 = α + β
  hP1 : D.target.angleAt 1 = α + β
  hP2 : D.target.angleAt 2 = α
conclusion:
  ∃ M s, 0 < M ∧ ↑s = a / c ∧ ↑s = 2 * Real.sin (α / 2) ∧ 0 < s ∧ s < 1 ∧ b = (1 - ↑s ^ 2) * c ∧ ↑N * (1 - s) = ↑M ^ 2 * (1 + s) ∧ ↑N / ↑M ^ 2 = (1 + s) / (1 - s) ∧ s = (↑N - ↑M ^ 2) / (↑N + ↑M ^ 2) ∧ D.target.oppLen 0 = ↑M * (1 + ↑s) * c ∧ D.target.oppLen 1 = ↑M * (1 + ↑s) * c ∧ D.target.oppLen 2 = ↑M * (1 + ↑s) * a ∧ (↑M * (1 + ↑s)) ^ 2 * c = ↑N * b ∧ ↑M ^ 2 = ↑N * ((1 - s) / (1 + s)) ∧ ↑s = D.target.oppLen 2 / D.target.oppLen 0
```

### Corollary 4 (shape determines the tile)

* Entry `T-C4`. Status: DONE-WITH-HYPOTHESIS. Statement read: none recorded.
* Assumptions and limits: Algebraic identity only; the geometric input is a hypothesis.
* Witness: No full witness recorded: No real tiling satisfying the hypotheses is known.

`Erdos634.Draft.BeesonRow4B.cor4` in `lean/Erdos634/Draft/BeesonRow4B.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hX : 0 < X
  hY : 0 ≤ Y
  hs : s = Y / X
  heq : N * (1 - s) = M ^ 2 * (1 + s)
conclusion:
  M ^ 2 = N * (X - Y) / (X + Y)
```

### Theorem 22 (one isosceles shape)

* Entry `T-T22`. Status: DONE. Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: none recorded
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.NSQM.b3prime` in `lean/Erdos634/Draft/B3Prime.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hN : Nat.Prime N
  hα : Erdos634.Draft.TheoremPConditional.IrrPi α
  hrel : 3 * α + 2 * β = Real.pi
  hmod : D.model.ThreeAlphaData α β a b c
  htgt : Erdos634.Draft.TheoremPConditional.TgtAngles D (α + β) (α + β) α
conclusion:
  False
```

### Theorem 23

* Entry `T-T23`. Status: DONE. Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: none recorded

`Erdos634.LaczL26.beeson_thm23_valid` in `lean/Erdos634/Draft/LaczFormalL26Beeson.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hrel : R.b * R.c = R.c ^ 2 - R.a ^ 2
  hx : R.b / R.c < 5698 / 10000
conclusion:
  ∃ T q, ∃ (hq : 0 < q), ∃ M C, C.region = T.carrier ∧ C.model = Erdos634.Realizable.scaleTri (1 / ↑q) ⋯ R.Δ ∧ dist (T.pts 2) (T.pts 0) = dist (T.pts 2) (T.pts 1) ∧ Erdos634.Geometry.cornerAngle (T.pts 0) (T.pts 2) (T.pts 1) = Erdos634.Geometry.cornerAngle (R.Δ.pts 1) (R.Δ.pts 0) (R.Δ.pts 2)
```

### Theorem 24

* Entry `T-T24`. Status: DONE. Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: none recorded

`Erdos634.BeesonT24Exists.beeson_thm24_exists` in `lean/Erdos634/Draft/BeesonT24Exists.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  ha : 0 < a
  hb : 0 < b
  h : a * a + c * b = c * c
  hg : a.gcd b = 1
  hlt : a * a * c < b * (a * a + b * b)
conclusion:
  ∃ lam n T x0 y0 x1 y1 x2 y2, ∃ (_ : 0 < Erdos634.CertCoord.det3 x0 y0 x1 y1 x2 y2), 0 < lam ∧ dist (T.pts 0) (T.pts 1) ^ 2 = ↑c ^ 2 ∧ dist (T.pts 0) (T.pts 2) ^ 2 = ↑b ^ 2 ∧ dist (T.pts 1) (T.pts 2) ^ 2 = ↑a ^ 2 ∧ (x1 - x0) ^ 2 + (y1 - y0) ^ 2 = ↑(lam * a * b * (a + c) * a) ^ 2 ∧ (x2 - x0) ^ 2 + (y2 - y0) ^ 2 = ↑(lam * a * b * (a + c) * c) ^ 2 ∧ (x2 - x1) ^ 2 + (y2 - y1) ^ 2 = ↑(lam * a * b * (a + c) * c) ^ 2 ∧ Erdos634.ZhangPara.Dis T (Erdos634.ZhangSporadic.TriSet x0 y0 x1 y1 x2 y2) n
```

`Erdos634.BeesonT24General.beeson_thm24` in `lean/Erdos634/Draft/BeesonT24General.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  ha : 0 < a
  hb : 0 < b
  hl : 0 < lam
  hρ : 0 < rho
  hX : 1 ≤ X
  h : a * a + c * b = c * c
  hr : c * c * rho < lam * a * b * (a + c)
  hh : lam * a ^ 3 * (a + c) < rho * c * (a * a + b * b)
  hxy : X * a + Y * b + lam * a ^ 3 * (a + c) = rho * c * (a * a + b * b)
conclusion:
  ∃ T x0 y0 x1 y1 x2 y2, ∃ (_ : 0 < Erdos634.CertCoord.det3 x0 y0 x1 y1 x2 y2), dist (T.pts 0) (T.pts 1) ^ 2 = ↑c ^ 2 ∧ dist (T.pts 0) (T.pts 2) ^ 2 = ↑b ^ 2 ∧ dist (T.pts 1) (T.pts 2) ^ 2 = ↑a ^ 2 ∧ (x1 - x0) ^ 2 + (y1 - y0) ^ 2 = ↑(lam * a * b * (a + c) * a) ^ 2 ∧ (x2 - x0) ^ 2 + (y2 - y0) ^ 2 = ↑(lam * a * b * (a + c) * c) ^ 2 ∧ (x2 - x1) ^ 2 + (y2 - y1) ^ 2 = ↑(lam * a * b * (a + c) * c) ^ 2 ∧ Erdos634.ZhangPara.Dis T (Erdos634.ZhangSporadic.TriSet x0 y0 x1 y1 x2 y2) ((a * c * rho) ^ 2 + (b * c * rho) ^ 2 + (c * (lam * a * (a + c) - c * rho)) ^ 2 + (a * a * rho) ^ 2 + (a * (lam * a * (a + c) - c * rho)) ^ 2 + 2 * (a * a * rho) * (lam * a * b * (a + c) - c * c * rho) + 2 * (lam * a * (a + c) - c * rho) * (X * a + Y * b))
```

### Corollary 6

* Entry `T-C6`. Status: DONE. Statement read: internal read recorded.
* Assumptions and limits: Records 2026-12-10: cor6_M_exists_unc_full states the tile (a,b,c) and the target sides L c^2, L b(b+2c), L c(b+c); M is defined as L(b+c-a), not linked to the colouring. cor6_M_exists_unc drops the side conjuncts.
* Witness: none recorded
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.BeesonMap19a.cor6_M_unc` in `lean/Erdos634/Draft/BeesonMap19a.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  ha : 0 < a
  hb : 0 < b
  hL : 0 < L
  h : a * a + c * b = c * c
  hN : N = L * L * ((b + c) * (b + 2 * c))
  m01 : dist (D.model.pts 0) (D.model.pts 1) ^ 2 = ↑c ^ 2
  m02 : dist (D.model.pts 0) (D.model.pts 2) ^ 2 = ↑b ^ 2
  m12 : dist (D.model.pts 1) (D.model.pts 2) ^ 2 = ↑a ^ 2
  t01 : dist (D.target.pts 0) (D.target.pts 1) ^ 2 = ↑(L * c ^ 2) ^ 2
  t02 : dist (D.target.pts 0) (D.target.pts 2) ^ 2 = ↑(L * b * (b + 2 * c)) ^ 2
  t12 : dist (D.target.pts 1) (D.target.pts 2) ^ 2 = ↑(L * c * (b + c)) ^ 2
conclusion:
  ∃ M, M = ↑L * (↑b + ↑c - ↑a) ∧ 0 < M ∧ 2 * Real.sin (Real.arccos ((↑b + ↑c) / (2 * ↑c)) / 2) = ↑a / ↑c
```

`Erdos634.Draft.BeesonMap19a.cor6_M_exists_unc` [auxiliary: helper, ingredient or statement definition; not the printed statement] in `lean/Erdos634/Draft/BeesonMap19a.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  ha : 0 < a
  hb : 0 < b
  h : a * a + c * b = c * c
  hg : (a.gcd b).gcd c = 1
conclusion:
  ∃ L, 0 < L ∧ ∃ T E, E.model = T ∧ ∃ M, M = ↑L * (↑b + ↑c - ↑a) ∧ 0 < M
```

`Erdos634.Draft.BeesonMap19a.tile_alpha_irr` [auxiliary: helper, ingredient or statement definition; not the printed statement] in `lean/Erdos634/Draft/BeesonMap19a.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  ha : 0 < a
  hb : 0 < b
  h : a * a + c * b = c * c
conclusion:
  ¬∃ r, Real.arccos ((↑b + ↑c) / (2 * ↑c)) = ↑r * Real.pi
```

`Erdos634.Draft.BeesonMapFix1.cor6_M_exists_unc_full` in `lean/Erdos634/Draft/BeesonMapFix1.lean`: hypotheses not extracted, axioms not checked.

### Lemma 54 (relation between two scale parameters)

* Entry `T-L54`. Status: DONE-WITH-HYPOTHESIS. Statement read: none recorded.
* Assumptions and limits: Algebraic identity only; the side formulae are hypotheses. Records: the numbering differs by one from the paper.
* Witness: No full witness recorded: No real tiling satisfying the hypotheses is known.

`Erdos634.Draft.BeesonRow4B.l53` in `lean/Erdos634/Draft/BeesonRow4B.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  ha : a ≠ 0
  hX : X = μ * c
  hY : Y = μ * a
  hXY : X * Y = N * a * b
conclusion:
  μ ^ 2 * c = N * b
```

### Lemma 55 (congruence conditions, one isosceles shape)

* Entry `T-L55`. Status: PARTIAL. Statement read: none recorded (the record marks it unaudited).
* Assumptions and limits: Partial: only the arithmetic divisibility steps; the gluing construction and the colouring step are not formalised.
* Witness: `Erdos634.Draft.BeesonMap30c.l55_wit`
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.BeesonRow4B.l54_ii` in `lean/Erdos634/Draft/BeesonRow4B.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hk : k ≠ 0
  hc : c = k ^ 2
  ha : a = k * m
  h : μ * c = M * (c + a)
conclusion:
  μ * k = M * (k + m)
```

`Erdos634.Draft.BeesonRow4B.l54_iii` in `lean/Erdos634/Draft/BeesonRow4B.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hX : k ∣ X
  ha : k ∣ a
  hc : k ∣ c
  hY : Y = q * b + k * t
  hsum : M * (a + b + c) = 2 * X - Y
  hcop : IsCoprime b k
conclusion:
  k ∣ M + q
```

`Erdos634.Draft.BeesonRow4B.l55_core` in `lean/Erdos634/Draft/BeesonRow4B.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hsq : Squarefree b
  hcop : IsCoprime b (c - a)
  hX : X ^ 2 = N * b * c
  hN : N * (c - a) = M ^ 2 * (c + a)
conclusion:
  b ∣ X
```

`Erdos634.Draft.BeesonMap30c.l55_k_dvd` in `lean/Erdos634/Draft/BeesonMap30c.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hka : k ∣ a
  hkc : k ∣ c
  hkb : IsCoprime k b
  hX : l * b = M * (a + c)
  hth18 : 2 * l - M = k * j
conclusion:
  k ∣ M
```

### Corollary 8

* Entry `T-C8`. Status: NOT-FORMALIZED. Statement read: none recorded.
* Assumptions and limits: No Lean statement. Records: the printed corollary depends on a computer filter that the paper does not specify.
* Witness: -

### Theorem 25

* Entry `T-T25`. Status: DONE. Statement read: internal read recorded.
* Assumptions and limits: Records 2026-12-10: t25_i and t25_ii assume alpha not in Q pi in place of non-similarity; M is not tied to the colouring; t25_ii allows a scale g. The N = 189 tiling is a witness.
* Witness: `Erdos634.BeesonMap33.t25_ii_primitive_189` (not checked); `Erdos634.BeesonMap33.prim189` (not checked)
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.BeesonMap33.dist_of_sq''` [auxiliary] in `lean/Erdos634/Draft/BeesonMap33a.lean`: hypotheses not extracted, axioms not checked.

`Erdos634.BeesonColoring.t25_i` in `lean/Erdos634/Draft/BeesonT25.lean`: hypotheses not extracted, axioms not checked.

`Erdos634.BeesonColoring.t25_ii` in `lean/Erdos634/Draft/BeesonT25ii.lean`: hypotheses not extracted, axioms not checked.

### Theorem 26

* Entry `T-T26`. Status: DONE. Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: none recorded
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Geometry.Row11.prime_excluded` in `lean/Erdos634/Draft/FluxDRow11Prime.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hα : ¬∃ r, α = ↑r * Real.pi
  hrel : 3 * α + 2 * β = Real.pi
  h : D.model.ThreeAlphaData α β a b c
  hP0 : D.target.angleAt 0 = α
  hP1 : D.target.angleAt 1 = α
  hN : Nat.Prime N
conclusion:
  False
```

`Erdos634.Geometry.Row11.prime_excluded_any_label` in `lean/Erdos634/Draft/Rows11_13AnyLabel.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hα : ¬∃ r, α = ↑r * Real.pi
  hrel : 3 * α + 2 * β = Real.pi
  h : D.model.ThreeAlphaData α β a b c
  ht : t₀ ≠ t₁
  hP0 : D.target.angleAt t₀ = α
  hP1 : D.target.angleAt t₁ = α
  hN : Nat.Prime N
conclusion:
  False
```

`Erdos634.Draft.BeesonMap27a.t27` in `lean/Erdos634/Draft/BeesonMap27a.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hN : Nat.Prime N
  hrel : 3 * α + 2 * β = Real.pi
  hm : D.model.ThreeAlphaData α β a b c
  hns : ¬Erdos634.BeesonColoring.Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) α β (2 * α + β)
conclusion:
  Erdos634.Draft.TheoremPConditional.TgtAngles D β β (3 * α) ∨ Erdos634.Draft.TheoremPConditional.TgtAngles D (2 * α) β (α + β)
```

### Corollary 9

* Entry `T-C9`. Status: NOT-FORMALIZED. Statement read: internal read recorded.
* Assumptions and limits: Records 2026-12-10: no Lean statement of the printed Corollary 9 (base angles alpha, N = L^2 + c^2 N1) was located. The listed tc9_if proves the shape of Corollary 5 (apex alpha) and is kept as an auxiliary declaration.
* Witness: -

`Erdos634.BeesonCor6.tc9_if` [auxiliary: helper, ingredient or statement definition; not the printed statement] in `lean/Erdos634/Draft/BeesonCor6.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hu : 0 < u
  huv : u < v
  hcop : u.Coprime v
conclusion:
  ∃ R, R.a = ↑(u * v) ∧ R.b = ↑(v * v - u * u) ∧ R.c = ↑(v * v) ∧ ∃ s, ∃ (hs : 0 < s), ∃ N D, dist (D.target.pts 2) (D.target.pts 0) = dist (D.target.pts 2) (D.target.pts 1) ∧ Erdos634.Geometry.cornerAngle (D.target.pts 0) (D.target.pts 2) (D.target.pts 1) = Erdos634.Geometry.cornerAngle (R.Δ.pts 1) (R.Δ.pts 0) (R.Δ.pts 2) ∧ D.model.Congruent (Erdos634.Realizable.scaleTri s ⋯ R.Δ)
```

### Theorem 27 (no prime N for these shapes)

* Entry `T-T27`. Status: DONE. Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: `Erdos634.Draft.BeesonMap27a.t16_wit`; Limited: The recorded witness (a 77-tile tiling) satisfies all hypotheses of t27 except primality of N.
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.BeesonMap27a.t27` in `lean/Erdos634/Draft/BeesonMap27a.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hN : Nat.Prime N
  hrel : 3 * α + 2 * β = Real.pi
  hm : D.model.ThreeAlphaData α β a b c
  hns : ¬Erdos634.BeesonColoring.Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) α β (2 * α + β)
conclusion:
  Erdos634.Draft.TheoremPConditional.TgtAngles D β β (3 * α) ∨ Erdos634.Draft.TheoremPConditional.TgtAngles D (2 * α) β (α + β)
```
