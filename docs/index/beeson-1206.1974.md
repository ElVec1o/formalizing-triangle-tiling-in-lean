# M. Beeson, arXiv:1206.1974

Item numbers follow arXiv version 7. Some later entries were compared with version 9, whose numbering differs in places (for example, the entry Theorem 11.18 here corresponds to Theorem 11.11 of version 9). Check the version before comparing.

[Back to the index](../INDEX.md). How to check a row: [CHECKING.md](../CHECKING.md). All reads are internal; no outside check.

| Item | Status | Statement read | Lean declarations | Axioms | Witness | Pending (not yet approved) | Remarks |
|---|---|---|---|---|---|---|---|
| Theorem 2.1 | PARTIAL | internal read recorded | `Erdos634.BeesonMap20b.sww_306090` | all standard | none recorded |  |  |
| Theorem 3.1<br><sub>shapes of isosceles targets and their tiles (after Laczkovich)</sub> | DONE | internal read recorded | `Erdos634.BeesonMap34.table3`<br>`Erdos634.BeesonMap34.Table3`<br>`Erdos634.BeesonMap34.AngSim`<br>`Erdos634.Draft.LaczFormal.table3_irr` | all standard | `Erdos634.BeesonMap34.table3_witness` |  |  |
| Lemma 4.1 | DONE | internal read recorded | `Erdos634.Draft.BeesonOOSWrap.lemma41` | all standard | `Erdos634.Draft.BeesonOOSWrap.witness41` |  |  |
| Lemma 4.2 | DONE | internal read recorded | `Erdos634.Draft.BeesonOOSWrap.lemma42` | all standard | `Erdos634.Draft.BeesonOOSWrap.witness42` |  |  |
| Lemma 4.3 | DONE | internal read recorded | `Erdos634.Draft.BeesonRow4A.lemma43_list`<br>`Erdos634.Draft.BeesonMap18a.lemma43_both` | all standard | `Erdos634.Draft.BeesonMap18a.wit_n3` |  |  |
| Lemma 4.4<br><sub>Pythagorean triples</sub> | PRINT-FALSE-REPAIRED | none recorded (the record marks it unaudited) | `Erdos634.Draft.BeesonOOSWrap.lemma44_classification`<br>`Erdos634.Draft.BeesonOOSWrap.lemma44_primitive`<br>`Erdos634.Draft.BeesonOOSWrap.lemma44_printed_false` | all standard | none recorded |  |  |
| Lemma 4.5 | DONE | internal read recorded | `Erdos634.Draft.BeesonOOSWrap.lemma45` | all standard | `Erdos634.Draft.BeesonOOSWrap.witness45` |  |  |
| Lemma 7.1<br><sub>first graph lemma, right tile</sub> | PARTIAL | none recorded (the record marks it unaudited) | `Erdos634.Draft.BeesonL71.lemma71_real`<br>`Erdos634.Draft.BeesonL71.lemma71_real_all`<br>`Erdos634.Draft.BeesonL71.lemma71_real_iso`<br>`Erdos634.Draft.BeesonL84.lemma71_real_w` | all standard | `Erdos634.Draft.BeesonL71.iso_witness`<br>No full witness recorded: No instance of the link hypothesis on a real tiling exists in Lean. A real right-isosceles dissection (BeesonFan2.witD) is a partial candidate for the other hypotheses (needs a Lean type check). Caution (automatic text check): no listed witness has a dissection or tiling structure in its type (checked in Lean, through three levels of project definitions), although a listed theorem is about tilings. Such a declaration may state only a conclusion, an instance of part of the hypotheses, or hide the tiling inside a definition: read it and its proof before treating it as a witness. |  |  |
| Lemma 7.2<br><sub>continuation of Lemma 7.1 (degrees in the graph)</sub> | PARTIAL | none recorded (the record marks it unaudited) | `Erdos634.BeesonL72.in_eq_out`<br>`Erdos634.BeesonL72.in_out_one`<br>`Erdos634.Draft.BeesonL81.run_relation_contra`<br>`Erdos634.Draft.BeesonL82.link_of_wall`<br>`Erdos634.Draft.BeesonL83.link_of_mismatch_print`<br>`Erdos634.Draft.BeesonL85.tail_unique`<br>`Erdos634.Draft.BeesonL85.no_boundary_chain`<br>`Erdos634.Draft.BeesonL85.link_of_mismatch_print_g` | all standard | `Erdos634.BeesonL72.witness_cycle`<br>No full witness recorded: The lemmas that conclude False cannot have a witness of their full hypothesis set (by design). Applying BeesonL84.noRelation_of_Qlam to BeesonFan2.witD would give the no-relation hypothesis on a real dissection; no single declaration states this. Caution (automatic text check): no listed witness has a dissection or tiling structure in its type (checked in Lean, through three levels of project definitions), although a listed theorem is about tilings. Such a declaration may state only a conclusion, an instance of part of the hypotheses, or hide the tiling inside a definition: read it and its proof before treating it as a witness. |  |  |
| Corollary 7.3<br><sub>corollary on the base side</sub> | PARTIAL | none recorded (the record marks it unaudited) | `Erdos634.Draft.BeesonRF18.cor73_real` | all standard | `Erdos634.Draft.BeesonRF18.cor73_real_witness`<br>`Erdos634.Draft.BeesonL88.witness_instance` |  |  |
| Lemma 7.4 | DONE | internal read recorded | `Erdos634.Wk31.l74_printed`<br>`Erdos634.BeesonFan3.l74_full`<br>`Erdos634.BeesonFan3.l74_shape` | all standard | `Erdos634.Wk31.l74_printed_witness` |  | names follow the later record |
| Lemma 7.5 | DONE | internal read recorded | `Erdos634.Wk32.l75_printed_i`<br>`Erdos634.Wk34.l75_printed_ii` | all standard | `Erdos634.Wk32.l75_printed_witness`<br>`Erdos634.Wk34.l75_printed_ii_witness` |  | names follow the later record |
| Theorem 7.6 | DONE | internal read recorded | `Erdos634.Wk31.thm76_printed`<br>`Erdos634.BeesonMap36.rat_branch_angles` | all standard | `Erdos634.BeesonMap36.wit_branch_angles`<br>Limited: The later read records an instance for clause (ii) only; there is no real instance for clause (iii) in the cited file. |  | names follow the later record |
| Lemma 7.7 | DONE | internal read recorded | `Erdos634.BeesonMap34.lemma77` | all standard | `Erdos634.BeesonMap34.lemma77_witness` |  |  |
| Theorem 7.8<br><sub>classification, right tile and isosceles target</sub> | DONE | internal read recorded | `Erdos634.Wk32.thm78_printed`<br>`Erdos634.BeesonMap36.thm78_real`<br>`Erdos634.BeesonMap36.thm78_real_full` | all standard | `Erdos634.Wk32.t710_witness_N10` |  |  |
| Corollary 7.9 | DONE | internal read recorded | `Erdos634.Wk32.c79_printed_all`<br>`Erdos634.BeesonMap36.c79_real`<br>`Erdos634.BeesonMap36.c79_two_real` | all standard | none recorded |  |  |
| Theorem 7.10<br><sub>which N occur, right tile and isosceles target</sub> | DONE | internal read recorded | `Erdos634.Draft.BeesonT710.thm710_i`<br>`Erdos634.Draft.BeesonT710.thm710_ii_if`<br>`Erdos634.Wk32.t710_ii_only_if`<br>`Erdos634.Draft.BeesonT710.thm710_iii`<br>`Erdos634.Draft.BeesonT710.thm710_iv`<br>`Erdos634.Wk32.t710_iv_only_if`<br>`Erdos634.Wk32.t710_v_printed` | all standard | `Erdos634.Wk34.t710_iv_only_if_witness` |  |  |
| Theorem 8.1<br><sub>table of rational angle cases</sub> | PARTIAL | none recorded | none | - | none recorded |  |  |
| Lemma 10.1 | PARTIAL | internal read recorded | `Erdos634.Draft.LaczFormal.RG.no_two_gamma_boundary`<br>`Erdos634.Draft.LaczFormal.RG.boundary_vtype` | all standard | none recorded |  |  |
| Lemma 10.2<br><sub>vertex counting identity</sub> | DONE-WITH-HYPOTHESIS | none recorded | `Erdos634.BeesonMap22e.l10_2_real`<br>`Erdos634.BeesonMap21c.l10_2_count` | all standard | No full witness recorded: No real tiling satisfying the hypotheses is known or built; only an abstract (counting) instance is recorded. |  |  |
| Lemma 10.3 | DONE | internal read recorded | `Erdos634.Draft.LaczFormal.RG.l10_3_real` | all standard | Possibly vacuous: Records: hypotheses unwitnessed (no tiling in the library has the required kind of vertex). |  |  |
| Lemma 10.4<br><sub>essential segments</sub> | PARTIAL | none recorded (the record marks it unaudited) | `Erdos634.Draft.BeesonRF23.nu_orth`<br>`Erdos634.Draft.BeesonRF23.relation_of_nu`<br>`Erdos634.Draft.BeesonRF23.essential_segment_relation`<br>`Erdos634.Draft.BeesonRF23.exists_maxSeg_edge`<br>`Erdos634.Draft.BeesonRF23.maxSeg_edge_unique`<br>`Erdos634.Draft.BeesonRF23.maxSeg_endpoints_vert`<br>`Erdos634.Draft.BeesonRF23.edge_in_unique_maxSet` | all standard | none recorded |  |  |
| Lemma 10.5<br><sub>boundary vertex lemma</sub> | DONE-WITH-HYPOTHESIS | none recorded | `Erdos634.Draft.LaczFormal.RG.l10_5_real`<br>`Erdos634.Draft.LaczFormal.RG.l10_5_real'`<br>`Erdos634.Draft.LaczFormal.RG.slen_ne_c` | all standard | `Erdos634.Draft.LaczFormal.RG.l10_5_local_witness`<br>Limited: Only a local model instance. The 1125-tile tiling (wit_1125_hyps) gives the tile-level hypotheses; the fan-level hypotheses are not witnessed. Caution (automatic text check): no listed witness has a dissection or tiling structure in its type (checked in Lean, through three levels of project definitions), although a listed theorem is about tilings. Such a declaration may state only a conclusion, an instance of part of the hypotheses, or hide the tiling inside a definition: read it and its proof before treating it as a witness. |  |  |
| Lemma 10.6<br><sub>segment with a relation for the longest side</sub> | PARTIAL | none recorded (the record marks it unaudited) | `Erdos634.Draft.BeesonRF23.essential_segment_relation`<br>`Erdos634.Draft.BeesonRF23.nu_orth` | all standard | none recorded |  |  |
| Theorem 10.7 | DONE | internal read recorded | `Erdos634.Draft.ZhangRat8Tri.beeson_thm107_tri`<br>`Erdos634.Draft.LaczFormal.RG.beeson_thm107_proved`<br>`Erdos634.Draft.BeesonRF18.thm107_printed` | all standard | `Erdos634.Draft.ZhangRat10Wit107.beeson_thm107_tri_wit`<br>`Erdos634.Draft.BeesonRF18.thm107_printed_wit` |  |  |
| Lemma 11.1<br><sub>side relation for the (alpha, beta, 2 alpha) tile</sub> | DONE-WITH-HYPOTHESIS | none recorded | `Erdos634.Draft.BeesonIsoL11Geo.l11_1_4` | all standard | none recorded |  |  |
| Lemma 11.2 | DONE | internal read recorded | `Erdos634.Draft.BeesonIsoArith.l11_2_fwd`<br>`Erdos634.Draft.BeesonIsoArith.l11_2_conv` | all standard | none recorded |  |  |
| Lemma 11.3 | DONE | internal read recorded | `Erdos634.Draft.BeesonIsoArith.l11_3` | all standard | none recorded |  |  |
| Lemma 11.4<br><sub>area equation</sub> | DONE-WITH-HYPOTHESIS | none recorded | `Erdos634.Draft.BeesonIsoL11Geo.l11_1_4` | all standard | none recorded |  |  |
| Lemma 11.5<br><sub>second area equation</sub> | DONE-WITH-HYPOTHESIS | none recorded | `Erdos634.Draft.BeesonIsoL11Geo.l11_5` | all standard | none recorded |  |  |
| Lemma 11.6 | DONE-WITH-HYPOTHESIS | internal read recorded | `Erdos634.Draft.BeesonIsoArith.l11_6` | all standard | none recorded |  |  |
| Theorem 11.7 | DONE | internal read recorded | `Erdos634.Draft.Wk84B1.t11_7`<br>`Erdos634.Geometry.Row4.not_squarefree` | all standard | `Erdos634.Draft.Wk86B.gamma2alpha_witness` |  | imports Lean code copied from M. Beeson (Apache-2.0) |
| Lemma 11.8<br><sub>no tile edge across between two sides</sub> | DONE-WITH-HYPOTHESIS | none recorded (the record marks it unaudited) | `Erdos634.Draft.LaczFormal.RG.beeson_l11_8`<br>`Erdos634.Draft.LaczFormal.RG.chord_no_tile`<br>`Erdos634.Draft.LaczFormal.RG.chord_walk`<br>`Erdos634.Draft.LaczFormal.RG.single_step_false` | all standard | `Erdos634.Draft.LaczFormal.RG.wit_1125_hyps` |  |  |
| Lemma 11.9<br><sub>tile on the base away from the corners</sub> | DONE-WITH-HYPOTHESIS | none recorded (the record marks it unaudited) | `Erdos634.Draft.LaczFormal.RG.beeson_l11_9`<br>`Erdos634.Draft.BeesonRF22A.l119_x_ne_a`<br>`Erdos634.Draft.LaczFormal.RG.l11_9_poly`<br>`Erdos634.Draft.LaczFormal.RG.l11_9_poly_C`<br>`Erdos634.Draft.BeesonRF22A.l119_arith_r` | all standard | `Erdos634.Draft.BeesonIsoL11Geo.wit_1125`<br>`Erdos634.Draft.LaczFormal.RG.wit_1125_hyps`<br>Limited: Erdos634.Draft.LaczFormal.RG.wit_1125_hyps states the hypotheses of the headline theorem beeson_l11_9 on a 1125-tile tiling (needs a Lean type check); the sub-lemmas with fan and convexity hypotheses are not covered. |  |  |
| Lemma 11.10<br><sub>number of tiles on the base</sub> | DONE-WITH-HYPOTHESIS | none recorded (the record marks it unaudited) | `Erdos634.Draft.LaczFormal.RG.beeson_l11_10`<br>`Erdos634.Draft.LaczFormal.RG.four_base`<br>`Erdos634.Draft.LaczFormal.RG.base_ge_three`<br>`Erdos634.Draft.LaczFormal.RG.two_tile_contra` | all standard | `Erdos634.Draft.LaczFormal.RG.wit_1125_hyps` |  |  |
| Lemma 11.11<br><sub>bound on tiles along a leg</sub> | PARTIAL | none recorded (the record marks it unaudited) | `Erdos634.Draft.BeesonRF24B.count_nm`<br>`Erdos634.Draft.BeesonRF24B.leg_counts`<br>`Erdos634.Draft.BeesonRF24B.eq_case_arith_19`<br>`Erdos634.Draft.BeesonRF27B.leg_counts_weak`<br>`Erdos634.Draft.BeesonRF27B.three_corners_side_vertex`<br>`Erdos634.Draft.BeesonRF27B.three_tiles_side_vertex`<br>`Erdos634.Draft.BeesonRF27B.count_weak` | all standard | No full witness recorded: The proved part is a counting statement about sets of tile indices; its geometric hypotheses are not shown on a real tiling. |  |  |
| Lemma 11.12<br><sub>size bounds on the tile sides</sub> | DONE-WITH-HYPOTHESIS | none recorded | `Erdos634.Draft.BeesonMap18c.l11_12_full`<br>`Erdos634.Draft.BeesonRow4B.l11_12_dvd` | all standard | `Erdos634.Draft.BeesonMap18c.wit_l11_12_full`<br>Limited: Arithmetic instance; the hypothesis taken from Lemma 11.11 is not derived geometrically. |  |  |
| Lemma 11.13<br><sub>boundary decomposition of a side</sub> | PARTIAL | none recorded | `Erdos634.Draft.LaczFormal.RG.side_has_c_step`<br>`Erdos634.Draft.LaczFormal.RG.side_has_b_step` | all standard | none recorded |  |  |
| Lemma 11.14<br><sub>finitely many candidate tiles for given N</sub> | DONE-WITH-HYPOTHESIS | none recorded | `Erdos634.Draft.BeesonMap18f.l11_14`<br>`Erdos634.Draft.BeesonMap18f.l11_14_of_tiling`<br>`Erdos634.Draft.BeesonMap18f.pbt_finite`<br>`Erdos634.Draft.BeesonMap18f.btFinset`<br>`Erdos634.Draft.BeesonMap18g.l11_14_w`<br>`Erdos634.Draft.BeesonMap18g.l11_14_of_tiling_w`<br>`Erdos634.Draft.BeesonMap18g.pbtw_finite` | all standard | `Erdos634.Draft.BeesonMap18f.wit_pbt_20`<br>`Erdos634.Draft.BeesonMap18g.wit_pbtw_20`<br>Limited: Arithmetic instance; the geometric hypotheses (from Lemmas 11.2, 11.11) are not proved. |  |  |
| Lemma 11.15<br><sub>decidability</sub> | PARTIAL | none recorded | `Erdos634.Draft.BeesonMap18f.hasPBT_iff` | all standard | none recorded |  |  |
| Lemma 11.16 | DONE | internal read recorded | `Erdos634.Draft.Wk86B.l11_16_printed` | all standard | `Erdos634.Draft.Wk86B.l11_16_printed_witness`<br>`Erdos634.Draft.BeesonMap18f.wit_pbt_20` |  | imports Lean code copied from M. Beeson (Apache-2.0) |
| Lemma 11.17<br><sub>boundary tiling lemma</sub> | DONE-WITH-HYPOTHESIS | none recorded (the record marks it unaudited) | `Erdos634.Draft.LaczFormal.RG.beeson_l11_17`<br>`Erdos634.Draft.LaczFormal.RG.l11_17_poly` | all standard | none recorded |  |  |
| Theorem 11.18<br><sub>lower bound for one tile family</sub> | DONE | internal read recorded | `Erdos634.Draft.Wk84B1.t11_18`<br>`Erdos634.Draft.BeesonRF24A.t1118_repaired`<br>`Erdos634.Draft.BeesonRF24B.t1118_conditional`<br>`Erdos634.Draft.LaczFormal.RG.walk_l_last`<br>`Erdos634.Draft.LaczFormal.RG.walk_l_first`<br>`Erdos634.Draft.LaczFormal.RG.apex_same_tile`<br>`Erdos634.Draft.BeesonRF27A.t1118_weak`<br>`Erdos634.Draft.BeesonRF27B.t1118_cond_weak` | all standard | `Erdos634.Draft.Wk86B.gamma2alpha_witness` |  | imports Lean code copied from M. Beeson (Apache-2.0) |
| Lemma 12.2<br><sub>segment lemma for the 2 pi/3 tile</sub> | PARTIAL | none recorded (the record marks it unaudited) | `Erdos634.Draft.BeesonL71.lemma122_fan_data`<br>`Erdos634.Draft.BeesonL71.lemma122_fan`<br>`Erdos634.Draft.BeesonL71.vertex_pattern_obt`<br>`Erdos634.Draft.BeesonL71.even_nonright_obt`<br>`Erdos634.Draft.BeesonL71.legs_lt_c_obt` | all standard | `Erdos634.Draft.BeesonL71.lemma122_tile_witness` (not checked)<br>Limited: Only tile-level hypotheses are witnessed; the fan-level hypotheses are not witnessed at a real vertex. |  |  |
| Lemma 12.3 | DONE | internal read recorded | `Erdos634.Draft.BeesonIso2a.beeson_l12_3` | all standard | `Erdos634.BeesonMap20a.l12_3_on_witness`<br>`Erdos634.BeesonMap20a.iso_hyps_witness`<br>Limited: The listed declaration l12_3_on_witness states only the conclusion for fixed numbers. An instance of all four hypotheses together is Erdos634.BeesonMap20a.iso_hyps_witness, now listed (the worked example in CHECKING.md compiles this check). |  |  |
| Lemma 12.4 | DONE | internal read recorded | `Erdos634.Draft.BeesonIso2a.beeson_l12_4` | all standard | `Erdos634.BeesonMap20a.l12_4_on_witness`<br>`Erdos634.BeesonMap20a.iso_hyps_witness`<br>Limited: The declaration l12_4_on_witness states a conclusion for fixed numbers. Erdos634.BeesonMap20a.iso_hyps_witness, now listed, states the hypotheses; the match for this entry needs a Lean type check. |  |  |
| Theorem 12.5<br><sub>the 2 pi/3 tile has rational side ratios</sub> | DONE-WITH-HYPOTHESIS | none recorded | `Erdos634.Draft.BeesonIso2a.beeson_t12_5` | all standard | Possibly vacuous: Records: the hypothesis on the target is unwitnessed; only the arithmetic part has an instance. |  |  |
| Lemma 12.6 | DONE | internal read recorded | `Erdos634.Draft.BeesonIsoArith.l12_6` | all standard | none recorded |  |  |
| Lemma 12.7 | DONE | internal read recorded | `Erdos634.Draft.BeesonIsoArith.l12_7` | all standard | none recorded |  |  |
| Lemma 12.8 | DONE | internal read recorded | `Erdos634.Draft.BeesonIso2c.beeson_l12_8_geo` | all standard | `Erdos634.BeesonMap20a.l12_8_on_witness`<br>Limited: The listed declaration states a conclusion for fixed numbers, not the hypotheses; compare with Erdos634.BeesonMap20a.iso_hyps_witness (not separately tested for this entry). |  |  |
| Lemma 12.9<br><sub>side formulae, 2 pi/3 isosceles case</sub> | DONE-WITH-HYPOTHESIS | none recorded (the record marks it unaudited) | `Erdos634.Draft.BeesonMap19c.l12_9_arith`<br>`Erdos634.Draft.BeesonMap19c.l12_9_geo` | all standard | `Erdos634.Draft.BeesonMap19c.l12_9_wit` |  |  |
| Theorem 12.10<br><sub>lower bound for the 2 pi/3 isosceles case</sub> | DONE | internal read recorded | `Erdos634.Draft.Wk84B1.t12_10` | all standard | `Erdos634.Draft.Wk86C.t12_10_hyps_witness` |  | imports Lean code copied from M. Beeson (Apache-2.0) |
| Theorem 12.11 | DONE | internal read recorded | `Erdos634.Draft.BeesonIsoT1211.beeson_12_11` | all standard | `Erdos634.BeesonMap20a.iso_hyps_witness` |  |  |
| Theorem 12.12<br><sub>finite candidate list for given N</sub> | DONE-WITH-HYPOTHESIS | none recorded | `Erdos634.BeesonMap20c.delta12`<br>`Erdos634.BeesonMap20c.delta12_complete_geo` | all standard | none recorded |  |  |
| Definition 6.1 | NOT-APPLICABLE | none recorded | `Erdos634.Draft.BeesonL71.LinkC` | all standard | - |  |  |
| Lemma 7.1c | NOT-APPLICABLE | none recorded | `Erdos634.Draft.BeesonFan.tile_one_c_spoke` | all standard | - |  |  |
| Lemma 7.2a | NOT-APPLICABLE | none recorded (the record marks it unaudited) | `Erdos634.Draft.BeesonL72.wall_counts` | all standard | - |  |  |
| Lemma 7.2b | NOT-APPLICABLE | none recorded (the record marks it unaudited) | `Erdos634.Draft.BeesonL71.left_max_unique` | all standard | - |  |  |
| Lemma 7.2c | NOT-APPLICABLE | none recorded (the record marks it unaudited) | `Erdos634.Draft.BeesonL72.no_straddle`<br>`Erdos634.Draft.BeesonL72.fan_no_straddle` | all standard | - |  |  |
| Definition 6.1iv | NOT-APPLICABLE | none recorded | `Erdos634.Draft.BeesonL71.LinkC'`<br>`Erdos634.Draft.BeesonL71.linkC'_linkC` | all standard | - |  |  |
| Lemma 7.2in | NOT-APPLICABLE | none recorded (the record marks it unaudited) | `Erdos634.Draft.BeesonL72.linkC'_in_degree` | all standard | - |  |  |
| Definition 6.1print | NOT-APPLICABLE | none recorded (the record marks it unaudited) | `Erdos634.Draft.BeesonL83.LinkCPrint`<br>`Erdos634.Draft.BeesonL84.link_next`<br>`Erdos634.Draft.BeesonL84.link_next_print` | all standard | - |  |  |
| Lemma 7.2wall | NOT-APPLICABLE | none recorded (the record marks it unaudited) | none | - | - |  |  |
| Lemma 7.2tail | NOT-APPLICABLE | none recorded (the record marks it unaudited) | `Erdos634.Draft.BeesonL85.tail_unique`<br>`Erdos634.Draft.BeesonL85.no_boundary_chain`<br>`Erdos634.Draft.BeesonL85.no_boundary_start` | all standard | - |  |  |
| Lemma 7.5NR | NOT-APPLICABLE | none recorded (the record marks it unaudited) | `Erdos634.Draft.BeesonL85.noRelation_of_inputs` | all standard | - |  |  |
| Theorem 7.10(i) | NOT-APPLICABLE | none recorded (the record marks it unaudited) | `Erdos634.Draft.BeesonT710.thm710_i` | all standard | - |  |  |
| Theorem 7.10(ii-if) | NOT-APPLICABLE | none recorded (the record marks it unaudited) | `Erdos634.Draft.BeesonT710.thm710_ii_if` | all standard | - |  |  |
| Theorem 7.10(iii) | NOT-APPLICABLE | none recorded (the record marks it unaudited) | `Erdos634.Draft.BeesonT710.thm710_iii` | all standard | - |  |  |
| Theorem 7.10(iv) | NOT-APPLICABLE | none recorded (the record marks it unaudited) | `Erdos634.Draft.BeesonT710.thm710_iv`<br>`Erdos634.Wk32.t710_iv_only_if` | all standard | `Erdos634.Wk34.t710_iv_only_if_witness` |  |  |
| Theorem 7.10(v) | NOT-APPLICABLE | none recorded (the record marks it unaudited) | none | - | - |  |  |

## Details

Given for theorems, for every entry with a restriction, and for entries with notes. "Hypotheses" are the binders of proposition type exactly as Lean prints them (white space collapsed). Data binders (the tiling, angles, numbers) are not repeated. A short list can hide strong assumptions inside a structure or a definition: read those definitions too.

### Theorem 2.1

* Entry `I-T2.1`. Status: PARTIAL. Statement read: internal read recorded.
* Assumptions and limits: Records 2026-12-10: only the 30-60-90 fragment (tile 30-60-90 and target similar gives N a square or 3m^2). The statement "N not a square forces right triangles", the dichotomy (i)/(ii) and its exclusivity are not stated.
* Witness: none recorded

`Erdos634.BeesonMap20b.sww_306090` in `lean/Erdos634/Draft/BeesonMap20b.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hs : Erdos634.Draft.TheoremPConditional.SimilarTM D
  hT : Erdos634.Draft.LaczFormal.TileAngles D (Real.pi / 6) (Real.pi / 3) (Real.pi / 2)
conclusion:
  IsSquare N ∨ ∃ m, N = 3 * m ^ 2
```

`Erdos634.BeesonMap20b.sww_306090_exists` [auxiliary: helper, ingredient or statement definition; not the printed statement] in `lean/Erdos634/Draft/BeesonMap20b.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hm : 0 < m
conclusion:
  ∃ D, Erdos634.Draft.TheoremPConditional.SimilarTM D ∧ Erdos634.Draft.LaczFormal.TileAngles D (Real.pi / 6) (Real.pi / 3) (Real.pi / 2)
```

### Theorem 3.1 (shapes of isosceles targets and their tiles (after Laczkovich))

* Entry `I-T3.1`. Status: DONE. Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: `Erdos634.BeesonMap34.table3_witness`
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.BeesonMap34.table3` in `lean/Erdos634/Draft/BeesonMap34a.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hiso : ∃ i j, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j
  hne : ¬Erdos634.Draft.TheoremPConditional.Equilateral D
conclusion:
  Erdos634.BeesonMap34.Table3 D
definition:
  Erdos634.BeesonMap34.Table3 := fun {N} D => Erdos634.BeesonMap34.AngSim D ∨ (∃ α β, Erdos634.Draft.LaczFormal.TileAngles D α β (Real.pi / 2) ∧ Erdos634.Draft.TheoremPConditional.TgtAngles D β β (2 * α)) ∨ (∃ α β, Erdos634.Draft.TheoremPConditional.IrrPi α ∧ Erdos634.Draft.LaczFormal.TileAngles D α β (2 * α) ∧ Erdos634.Draft.TheoremPConditional.TgtAngles D α α (Real.pi - 2 * α)) ∨ (∃ α β, Erdos634.Draft.TheoremPConditional.IrrPi α ∧ Erdos634.Draft.LaczFormal.TileAngles D α β (2 * Real.pi / 3) ∧ Erdos634.Draft.TheoremPConditional.TgtAngles D α α (Real.pi - 2 * α)) ∨ (∃ α β, Erdos634.Draft.TheoremPConditional.IrrPi α ∧ 3 * α + 2 * β = Real.pi ∧ Erdos634.Draft.LaczFormal.TileAngles D α β (2 * α + β) ∧ Erdos634.Draft.TheoremPConditional.TgtAngles D α α (α + 2 * β)) ∨ (∃ α β, Erdos634.Draft.TheoremPConditional.IrrPi α ∧ 3 * α + 2 * β = Real.pi ∧ Erdos634.Draft.LaczFormal.TileAngles D α β (2 * α + β) ∧ Erdos634.Draft.TheoremPConditional.TgtAngles D β β (3 * α)) ∨ ∃ α β, Erdos634.Draft.TheoremPConditional.IrrPi α ∧ 3 * α + 2 * β = Real.pi ∧ Erdos634.Draft.LaczFormal.TileAngles D α β (2 * α + β) ∧ Erdos634.Draft.TheoremPConditional.TgtAngles D (α + β) (α + β) α
```

`Erdos634.BeesonMap34.Table3` in `lean/Erdos634/Draft/BeesonMap34a.lean` (def; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  Prop
definition:
  Erdos634.BeesonMap34.Table3 := fun {N} D => Erdos634.BeesonMap34.AngSim D ∨ (∃ α β, Erdos634.Draft.LaczFormal.TileAngles D α β (Real.pi / 2) ∧ Erdos634.Draft.TheoremPConditional.TgtAngles D β β (2 * α)) ∨ (∃ α β, Erdos634.Draft.TheoremPConditional.IrrPi α ∧ Erdos634.Draft.LaczFormal.TileAngles D α β (2 * α) ∧ Erdos634.Draft.TheoremPConditional.TgtAngles D α α (Real.pi - 2 * α)) ∨ (∃ α β, Erdos634.Draft.TheoremPConditional.IrrPi α ∧ Erdos634.Draft.LaczFormal.TileAngles D α β (2 * Real.pi / 3) ∧ Erdos634.Draft.TheoremPConditional.TgtAngles D α α (Real.pi - 2 * α)) ∨ (∃ α β, Erdos634.Draft.TheoremPConditional.IrrPi α ∧ 3 * α + 2 * β = Real.pi ∧ Erdos634.Draft.LaczFormal.TileAngles D α β (2 * α + β) ∧ Erdos634.Draft.TheoremPConditional.TgtAngles D α α (α + 2 * β)) ∨ (∃ α β, Erdos634.Draft.TheoremPConditional.IrrPi α ∧ 3 * α + 2 * β = Real.pi ∧ Erdos634.Draft.LaczFormal.TileAngles D α β (2 * α + β) ∧ Erdos634.Draft.TheoremPConditional.TgtAngles D β β (3 * α)) ∨ ∃ α β, Erdos634.Draft.TheoremPConditional.IrrPi α ∧ 3 * α + 2 * β = Real.pi ∧ Erdos634.Draft.LaczFormal.TileAngles D α β (2 * α + β) ∧ Erdos634.Draft.TheoremPConditional.TgtAngles D (α + β) (α + β) α
```

`Erdos634.BeesonMap34.AngSim` in `lean/Erdos634/Draft/BeesonMap34a.lean` (def; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  Prop
definition:
  Erdos634.BeesonMap34.AngSim := fun {N} D => ∃ σ, ∀ (k : Fin 3), D.model.angleAt (σ k) = D.target.angleAt k
```

`Erdos634.Draft.LaczFormal.table3_irr` in `lean/Erdos634/Draft/LaczFormalL5.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hiso : ∃ i j, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j
  hne : ¬Erdos634.Draft.TheoremPConditional.Equilateral D
  hirr : ∃ k, Erdos634.Draft.TheoremPConditional.IrrPi (D.model.angleAt k)
conclusion:
  Erdos634.Draft.TheoremPConditional.SimilarTM D ∨ (∃ α β, Erdos634.Draft.TheoremPConditional.IrrPi α ∧ Erdos634.Draft.LaczFormal.TileAngles D α β (Real.pi / 2) ∧ Erdos634.Draft.TheoremPConditional.TgtAngles D β β (2 * α)) ∨ (∃ α β, Erdos634.Draft.TheoremPConditional.IrrPi α ∧ Erdos634.Draft.LaczFormal.TileAngles D α β (2 * α) ∧ Erdos634.Draft.TheoremPConditional.TgtAngles D α α (Real.pi - 2 * α)) ∨ (∃ α β, Erdos634.Draft.TheoremPConditional.IrrPi α ∧ Erdos634.Draft.LaczFormal.TileAngles D α β (2 * Real.pi / 3) ∧ Erdos634.Draft.TheoremPConditional.TgtAngles D α α (Real.pi - 2 * α)) ∨ (∃ α β, Erdos634.Draft.TheoremPConditional.IrrPi α ∧ 3 * α + 2 * β = Real.pi ∧ Erdos634.Draft.LaczFormal.TileAngles D α β (2 * α + β) ∧ Erdos634.Draft.TheoremPConditional.TgtAngles D α α (α + 2 * β)) ∨ (∃ α β, Erdos634.Draft.TheoremPConditional.IrrPi α ∧ 3 * α + 2 * β = Real.pi ∧ Erdos634.Draft.LaczFormal.TileAngles D α β (2 * α + β) ∧ Erdos634.Draft.TheoremPConditional.TgtAngles D β β (3 * α)) ∨ ∃ α β, Erdos634.Draft.TheoremPConditional.IrrPi α ∧ 3 * α + 2 * β = Real.pi ∧ Erdos634.Draft.LaczFormal.TileAngles D α β (2 * α + β) ∧ Erdos634.Draft.TheoremPConditional.TgtAngles D (α + β) (α + β) α
```

### Lemma 4.4 (Pythagorean triples)

* Entry `I-L4.4`. Status: PRINT-FALSE-REPAIRED. Statement read: none recorded (the record marks it unaudited).
* Assumptions and limits: The printed parametrisation is false as stated (it omits a common factor and the swap of the two legs; lemma44_printed_false is the instance 6, 8, 10). lemma44_classification is the corrected form with both. lemma44_primitive assumes gcd(x,y)=1, x odd, z>0.
* Witness: none recorded

`Erdos634.Draft.BeesonOOSWrap.lemma44_classification` in `lean/Erdos634/Draft/BeesonOOSWrap.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  x ^ 2 + y ^ 2 = z ^ 2 ↔ ∃ k m n, (x = k * (m ^ 2 - n ^ 2) ∧ y = k * (2 * m * n) ∨ x = k * (2 * m * n) ∧ y = k * (m ^ 2 - n ^ 2)) ∧ (z = k * (m ^ 2 + n ^ 2) ∨ z = -k * (m ^ 2 + n ^ 2))
```

`Erdos634.Draft.BeesonOOSWrap.lemma44_primitive` in `lean/Erdos634/Draft/BeesonOOSWrap.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  h : x ^ 2 + y ^ 2 = z ^ 2
  hg : x.gcd y = 1
  hx : x % 2 = 1
  hz : 0 < z
conclusion:
  ∃ m n, x = m ^ 2 - n ^ 2 ∧ y = 2 * m * n ∧ z = m ^ 2 + n ^ 2 ∧ m.gcd n = 1
```

`Erdos634.Draft.BeesonOOSWrap.lemma44_printed_false` in `lean/Erdos634/Draft/BeesonOOSWrap.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  6 ^ 2 + 8 ^ 2 = 10 ^ 2 ∧ ¬∃ m k, 6 = m ^ 2 - k ^ 2 ∧ 8 = 2 * m * k ∧ 10 = m ^ 2 + k ^ 2
```

### Lemma 7.1 (first graph lemma, right tile)

* Entry `I-L7.1`. Status: PARTIAL. Statement read: none recorded (the record marks it unaudited).
* Assumptions and limits: Assumes a link of the project's LinkC (or LinkUse) form, and, unless the two acute angles are equal, the condition L71Hyp on those angles. Records: the Lean link definition is not word for word the printed definition.
* Witness: `Erdos634.Draft.BeesonL71.iso_witness`; No full witness recorded: No instance of the link hypothesis on a real tiling exists in Lean. A real right-isosceles dissection (BeesonFan2.witD) is a partial candidate for the other hypotheses (needs a Lean type check). Caution (automatic text check): no listed witness has a dissection or tiling structure in its type (checked in Lean, through three levels of project definitions), although a listed theorem is about tilings. Such a declaration may state only a conclusion, an instance of part of the hypotheses, or hide the tiling inside a definition: read it and its proof before treating it as a witness.
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.BeesonL71.lemma71_real` in `lean/Erdos634/Draft/BeesonL71N.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hR : Erdos634.BeesonMap22a.mA D kR = Real.pi / 2
  hαβ : Erdos634.BeesonMap22a.mA D (kR + 1) ≠ Erdos634.BeesonMap22a.mA D (kR + 2)
  hH : Erdos634.BeesonL71.L71Hyp (Erdos634.BeesonMap22a.mA D (kR + 1)) (Erdos634.BeesonMap22a.mA D (kR + 2))
  hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2))
  hL : Erdos634.Draft.BeesonL71.LinkC D.toDissection c X Y
conclusion:
  ∃ F y z, Erdos634.Draft.LaczFormal.Graph.Par (F.p z) (F.q y) ∧ (Erdos634.Draft.LaczFormal.Graph.nsq (F.q y) = c ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.p z) ≠ c ^ 2 ∨ Erdos634.Draft.LaczFormal.Graph.nsq (F.q y) ≠ c ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.p z) = c ^ 2)
```

`Erdos634.Draft.BeesonL71.lemma71_real_all` in `lean/Erdos634/Draft/BeesonL71O.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hR : Erdos634.BeesonMap22a.mA D kR = Real.pi / 2
  hH : Erdos634.BeesonL71.L71Hyp (Erdos634.BeesonMap22a.mA D (kR + 1)) (Erdos634.BeesonMap22a.mA D (kR + 2))
  hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2))
  hL : Erdos634.Draft.BeesonL71.LinkC D.toDissection c X Y
conclusion:
  ∃ F y z, Erdos634.Draft.LaczFormal.Graph.Par (F.p z) (F.q y) ∧ (Erdos634.Draft.LaczFormal.Graph.nsq (F.q y) = c ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.p z) ≠ c ^ 2 ∨ Erdos634.Draft.LaczFormal.Graph.nsq (F.q y) ≠ c ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.p z) = c ^ 2)
```

`Erdos634.Draft.BeesonL71.lemma71_real_iso` in `lean/Erdos634/Draft/BeesonL71O.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hR : Erdos634.BeesonMap22a.mA D kR = Real.pi / 2
  hαβ : Erdos634.BeesonMap22a.mA D (kR + 1) = Erdos634.BeesonMap22a.mA D (kR + 2)
  hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2))
  hL : Erdos634.Draft.BeesonL71.LinkC D.toDissection c X Y
conclusion:
  ∃ F y z, Erdos634.Draft.LaczFormal.Graph.Par (F.p z) (F.q y) ∧ (Erdos634.Draft.LaczFormal.Graph.nsq (F.q y) = c ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.p z) ≠ c ^ 2 ∨ Erdos634.Draft.LaczFormal.Graph.nsq (F.q y) ≠ c ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.p z) = c ^ 2)
```

`Erdos634.Draft.BeesonL84.lemma71_real_w` in `lean/Erdos634/Draft/BeesonL84C.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hR : Erdos634.BeesonMap22a.mA D kR = Real.pi / 2
  hH : Erdos634.BeesonL71.L71Hyp (Erdos634.BeesonMap22a.mA D (kR + 1)) (Erdos634.BeesonMap22a.mA D (kR + 2))
  hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2))
  hL : Erdos634.Draft.BeesonL84.LinkUse D.toDissection c X Y
conclusion:
  Y ∈ interior D.target.carrier ∧ ∃ F y z, Erdos634.Draft.LaczFormal.Graph.Par (F.p z) (F.q y) ∧ (Erdos634.Draft.LaczFormal.Graph.nsq (F.q y) = c ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.p z) ≠ c ^ 2 ∨ Erdos634.Draft.LaczFormal.Graph.nsq (F.q y) ≠ c ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.p z) = c ^ 2) ∧ (∃ k, (D.tile ↑y).pts k = Y) ∧ (∃ k, (D.tile ↑z).pts k = Y) ∧ ∀ (d : Erdos634.Geometry.Plane), Erdos634.Draft.LaczFormal.Graph.toV2 d = F.q y → ∀ (x : ℝ), 0 < x → Erdos634.Draft.BeesonL71.LeftMax D.toDissection Y (Y + x • d)
```

### Lemma 7.2 (continuation of Lemma 7.1 (degrees in the graph))

* Entry `I-L7.2`. Status: PARTIAL. Statement read: none recorded (the record marks it unaudited).
* Assumptions and limits: Not the whole lemma. The degree statements are for an abstract directed graph with in-degree at most 1 and a successor at every head. The geometric steps assume NoRelation and further local data (a wall segment, interior point, no straddling, left-maximality) that are not derived. Records: boundary case, starting link and termination are open.
* Witness: `Erdos634.BeesonL72.witness_cycle`; No full witness recorded: The lemmas that conclude False cannot have a witness of their full hypothesis set (by design). Applying BeesonL84.noRelation_of_Qlam to BeesonFan2.witD would give the no-relation hypothesis on a real dissection; no single declaration states this. Caution (automatic text check): no listed witness has a dissection or tiling structure in its type (checked in Lean, through three levels of project definitions), although a listed theorem is about tilings. Such a declaration may state only a conclusion, an instance of part of the hypotheses, or hide the tiling inside a definition: read it and its proof before treating it as a witness.
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.BeesonL72.in_eq_out` in `lean/Erdos634/Draft/BeesonL72Graph.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hin : ∀ (Q : V), Erdos634.BeesonL72.indeg E Q ≤ 1
  hi : ∀ (P Q : V), E P Q → ∃ R, E Q R
conclusion:
  Erdos634.BeesonL72.indeg E Q = Erdos634.BeesonL72.outdeg E Q
```

`Erdos634.BeesonL72.in_out_one` in `lean/Erdos634/Draft/BeesonL72Graph.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hin : ∀ (Q : V), Erdos634.BeesonL72.indeg E Q ≤ 1
  hi : ∀ (P Q : V), E P Q → ∃ R, E Q R
  h : E P Q
conclusion:
  Erdos634.BeesonL72.indeg E Q = 1 ∧ Erdos634.BeesonL72.outdeg E Q = 1
```

`Erdos634.Draft.BeesonL81.run_relation_contra` in `lean/Erdos634/Draft/BeesonL81E.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hno : Erdos634.Draft.BeesonL77.NoRelation D
  hf : f ≠ 0
  hXR : X ≠ R
  hS : segment ℝ X R ⊆ {y | f y = c0}
  hint : openSegment ℝ X R ⊆ interior D.target.carrier
  hwall : ∀ y ∈ openSegment ℝ X R, ∀ (i : Fin N), y ∉ interior (D.tile i).carrier
  hns1 : ¬Erdos634.Draft.BeesonL81.Straddles D.toDissection f c0 X R
  hns2 : ¬Erdos634.Draft.BeesonL81.Straddles D.toDissection (-f) (-c0) X R
  Hnear : ∀ e ∈ D.lineChain f c0, (D.tile e.1).edge e.2 ⊆ segment ℝ X R → Erdos634.Draft.BeesonFan9.elen D e = Erdos634.EdgeWordConversion.sideLen D 2
  he0 : e0 ∈ D.lineChain (-f) (-c0)
  hs : 0 < s
  ha0 : (D.tile e0.1).pts e0.2 = X ∧ (D.tile e0.1).pts (e0.2 + 1) = X + s • (R - X) ∨ (D.tile e0.1).pts (e0.2 + 1) = X ∧ (D.tile e0.1).pts e0.2 = X + s • (R - X)
  hnc : Erdos634.Draft.BeesonFan9.elen D e0 ≠ Erdos634.EdgeWordConversion.sideLen D 2
conclusion:
  False
```

`Erdos634.Draft.BeesonL82.link_of_wall` in `lean/Erdos634/Draft/BeesonL82H.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hno : Erdos634.Draft.BeesonL77.NoRelation D
  hW : Erdos634.Draft.BeesonL71.InternalSeg D.toDissection Q Y
  hg : g ≠ 0
  hgf : ∀ (y : Erdos634.Geometry.Plane), g y = g0 + eps * Erdos634.Geometry.cross (Y - Q) (y - Q)
  heps : eps = 1 ∨ eps = -1
  hec : ec ∈ D.lineChain g g0
  hsc : 0 < sc
  aec : (D.tile ec.1).pts ec.2 = Q ∧ (D.tile ec.1).pts (ec.2 + 1) = Q + sc • (Y - Q) ∨ (D.tile ec.1).pts (ec.2 + 1) = Q ∧ (D.tile ec.1).pts ec.2 = Q + sc • (Y - Q)
  hcc : Erdos634.Draft.BeesonFan9.elen D ec = Erdos634.EdgeWordConversion.sideLen D 2
  he0 : e0 ∈ D.lineChain (-g) (-g0)
  hs0 : 0 < s0
  a0 : (D.tile e0.1).pts e0.2 = Q ∧ (D.tile e0.1).pts (e0.2 + 1) = Q + s0 • (Y - Q) ∨ (D.tile e0.1).pts (e0.2 + 1) = Q ∧ (D.tile e0.1).pts e0.2 = Q + s0 • (Y - Q)
  hnc : Erdos634.Draft.BeesonFan9.elen D e0 ≠ Erdos634.EdgeWordConversion.sideLen D 2
  hYn : ∀ e ∈ D.lineChain g g0, Y ∉ openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))
  hYf : ∀ e ∈ D.lineChain (-g) (-g0), Y ∉ openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))
  hLM : ∀ (ρ : ℝ), 0 < ρ → ρ ≤ 1 → Erdos634.Draft.BeesonL71.LeftMax D.toDissection Q (Q + ρ • (Y - Q))
conclusion:
  ∃ ρ, 0 < ρ ∧ ρ ≤ 1 ∧ (Erdos634.Draft.BeesonL71.LinkC' D.toDissection (Erdos634.EdgeWordConversion.sideLen D 2) Q (Q + ρ • (Y - Q)) ∨ Q + ρ • (Y - Q) ∈ openSegment ℝ ((D.tile e0.1).pts e0.2) ((D.tile e0.1).pts (e0.2 + 1)) ∧ Erdos634.Draft.BeesonL71.InternalSeg D.toDissection Q (Q + ρ • (Y - Q)))
```

`Erdos634.Draft.BeesonL83.link_of_mismatch_print` in `lean/Erdos634/Draft/BeesonL83G.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hno : Erdos634.Draft.BeesonL77.NoRelation D
  hQ : Q ∈ interior D.target.carrier
  hvy : ∃ k, (D.tile ↑y).pts k = Q
  hvz : ∃ k, (D.tile ↑z).pts k = Q
  hpar : Erdos634.Draft.LaczFormal.Graph.Par (F.p z) (F.q y)
  hx : Erdos634.Draft.LaczFormal.Graph.nsq (F.q y) = Erdos634.EdgeWordConversion.sideLen D 2 ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.p z) ≠ Erdos634.EdgeWordConversion.sideLen D 2 ^ 2 ∨ Erdos634.Draft.LaczFormal.Graph.nsq (F.q y) ≠ Erdos634.EdgeWordConversion.sideLen D 2 ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.p z) = Erdos634.EdgeWordConversion.sideLen D 2 ^ 2
  hLM : ∀ (d : Erdos634.Geometry.Plane), Erdos634.Draft.LaczFormal.Graph.toV2 d = F.q y → ∀ (x : ℝ), 0 < x → Erdos634.Draft.BeesonL71.LeftMax D.toDissection Q (Q + x • d)
conclusion:
  ∃ R, Erdos634.Draft.BeesonL83.LinkCPrint D.toDissection (Erdos634.EdgeWordConversion.sideLen D 2) Q R
```

`Erdos634.Draft.BeesonL85.tail_unique` in `lean/Erdos634/Draft/BeesonL85G.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hL : Erdos634.Draft.BeesonL83.LinkCPrint D c X Y
  hL' : Erdos634.Draft.BeesonL83.LinkCPrint D c X' Y
conclusion:
  X = X'
```

`Erdos634.Draft.BeesonL85.no_boundary_chain` in `lean/Erdos634/Draft/BeesonL85B.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hF : F.Finite
  hnext : ∀ (x y : V), Lk x y → ∃ z, Lk y z
  hinj : ∀ (x x' y : V), Lk x y → Lk x' y → x = x'
  hhead : ∀ (x y : V), Lk x y → y ∈ F ∧ ¬B y
  hq : B q
  hstart : ∃ r, Lk q r
conclusion:
  False
```

`Erdos634.Draft.BeesonL85.link_of_mismatch_print_g` in `lean/Erdos634/Draft/BeesonL85L.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hno : Erdos634.Draft.BeesonL77.NoRelation D
  hvy : ∃ k, (D.tile ↑y).pts k = Q
  hvz : ∃ k, (D.tile ↑z).pts k = Q
  hpar : Erdos634.Draft.LaczFormal.Graph.Par (F.p z) (F.q y)
  hx : Erdos634.Draft.LaczFormal.Graph.nsq (F.q y) = Erdos634.EdgeWordConversion.sideLen D 2 ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.p z) ≠ Erdos634.EdgeWordConversion.sideLen D 2 ^ 2 ∨ Erdos634.Draft.LaczFormal.Graph.nsq (F.q y) ≠ Erdos634.EdgeWordConversion.sideLen D 2 ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.p z) = Erdos634.EdgeWordConversion.sideLen D 2 ^ 2
  hseg : ∀ (d : Erdos634.Geometry.Plane), d ≠ 0 → Erdos634.Draft.LaczFormal.Graph.toV2 d = F.q y → ∀ (t : ℝ), 0 < t → Q + t • d ∈ D.target.carrier → openSegment ℝ Q (Q + t • d) ⊆ interior D.target.carrier
  hLM : ∀ (d : Erdos634.Geometry.Plane), Erdos634.Draft.LaczFormal.Graph.toV2 d = F.q y → ∀ (x : ℝ), 0 < x → Erdos634.Draft.BeesonL71.LeftMax D.toDissection Q (Q + x • d)
conclusion:
  ∃ R, Erdos634.Draft.BeesonL83.LinkCPrint D.toDissection (Erdos634.EdgeWordConversion.sideLen D 2) Q R
```

### Corollary 7.3 (corollary on the base side)

* Entry `I-C7.3`. Status: PARTIAL. Statement read: none recorded (the record marks it unaudited).
* Assumptions and limits: Only the branch with the angle model.angleAt 2 an irrational multiple of pi (IrrPi), right angle at model vertex 1, and under NoRelation. Records: the rational branch is not covered.
* Witness: `Erdos634.Draft.BeesonRF18.cor73_real_witness`; `Erdos634.Draft.BeesonL88.witness_instance`
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.BeesonRF18.cor73_real` in `lean/Erdos634/Draft/BeesonRF18A.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hiso : dist (D.target.pts 0) (D.target.pts 1) = dist (D.target.pts 1) (D.target.pts 2)
  hang : D.target.angleAt 0 = D.model.angleAt 0
  hright : D.model.angleAt 1 = Real.pi / 2
  hirr2 : Erdos634.Draft.TheoremPConditional.IrrPi (D.model.angleAt 2)
  hno : Erdos634.Draft.BeesonL77.NoRelation D
conclusion:
  ((∀ (e : Fin N × Fin 3), Erdos634.Draft.BeesonFan9.OnSide D 2 e → Erdos634.Draft.BeesonFan9.elen D e = Erdos634.EdgeWordConversion.sideLen D 2) ∧ (∀ (e : Fin N × Fin 3), Erdos634.Draft.BeesonFan9.OnSide D 0 e → Erdos634.Draft.BeesonFan9.elen D e ≠ Erdos634.EdgeWordConversion.sideLen D 2) ∧ ∀ (e : Fin N × Fin 3), Erdos634.Draft.BeesonFan9.OnSide D 1 e → Erdos634.Draft.BeesonFan9.elen D e ≠ Erdos634.EdgeWordConversion.sideLen D 2) ∨ (∀ (e : Fin N × Fin 3), Erdos634.Draft.BeesonFan9.OnSide D 0 e → Erdos634.Draft.BeesonFan9.elen D e = Erdos634.EdgeWordConversion.sideLen D 2) ∧ (∀ (e : Fin N × Fin 3), Erdos634.Draft.BeesonFan9.OnSide D 1 e → Erdos634.Draft.BeesonFan9.elen D e = Erdos634.EdgeWordConversion.sideLen D 2) ∧ ∀ (e : Fin N × Fin 3), Erdos634.Draft.BeesonFan9.OnSide D 2 e → Erdos634.Draft.BeesonFan9.elen D e ≠ Erdos634.EdgeWordConversion.sideLen D 2
```

### Theorem 7.6

* Entry `I-T7.6`. Status: DONE. Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: `Erdos634.BeesonMap36.wit_branch_angles`; Limited: The later read records an instance for clause (ii) only; there is no real instance for clause (iii) in the cited file.
* Names: The project's status table lists other (different, weaker or abbreviated) declarations for this entry; the names given here are those of the later record.
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Wk31.thm76_printed` in `lean/Erdos634/Draft/Wk31T76Print.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  ht : Erdos634.Draft.LaczFormal.TileAngles D α β (Real.pi / 2)
  hg : Erdos634.Draft.TheoremPConditional.TgtAngles D β β (2 * α)
  hq : ∃ q, α = ↑q * Real.pi
conclusion:
  (Even N ∧ ∃ m, N = 2 * m ^ 2) ∨ IsSquare N ∧ β = Real.pi / 4 ∨ ∃ k, N = 6 * k ^ 2 ∧ (β = Real.pi / 6 ∧ α = Real.pi / 3 ∨ β = Real.pi / 3 ∧ α = Real.pi / 6)
```

`Erdos634.BeesonMap36.rat_branch_angles` in `lean/Erdos634/Draft/BeesonMap36h.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  ht : Erdos634.Draft.LaczFormal.TileAngles D α β (Real.pi / 2)
  hg : Erdos634.Draft.TheoremPConditional.TgtAngles D β β (2 * α)
  hq : ∃ q, α = ↑q * Real.pi
conclusion:
  (∃ k, N = 2 * k ^ 2) ∨ IsSquare N ∧ α = Real.pi / 4 ∧ β = Real.pi / 4 ∨ (∃ k, N = 6 * k ^ 2 ∧ α = Real.pi / 3 ∧ β = Real.pi / 6) ∨ ∃ k, N = 6 * k ^ 2 ∧ α = Real.pi / 6 ∧ β = Real.pi / 3
```

### Theorem 7.8 (classification, right tile and isosceles target)

* Entry `I-T7.8`. Status: DONE. Statement read: internal read recorded.
* Assumptions and limits: Records: the Lean statement is more general than the paper's and uses a different proof route.
* Witness: `Erdos634.Wk32.t710_witness_N10`
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Wk32.thm78_printed` in `lean/Erdos634/Draft/Wk32T78Print.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hiso : ∃ i j, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j
  ht : Erdos634.Draft.LaczFormal.TileAngles D α β (Real.pi / 2)
conclusion:
  IsSquare N ∧ α = Real.pi / 4 ∧ β = Real.pi / 4 ∨ (∃ k, N = 2 * k ^ 2) ∨ (∃ k, N = 6 * k ^ 2 ∧ (β = Real.pi / 6 ∨ α = Real.pi / 6)) ∨ Even N ∧ (∃ x y, N = x ^ 2 + y ^ 2) ∧ ∃ u v, N = 2 * (u ^ 2 + v ^ 2)
```

`Erdos634.BeesonMap36.thm78_real` in `lean/Erdos634/Draft/BeesonMap36e.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hiso : ∃ i j, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j
  hne : ¬Erdos634.Draft.TheoremPConditional.Equilateral D
  ht : Erdos634.Draft.LaczFormal.TileAngles D α β (Real.pi / 2)
conclusion:
  Erdos634.BeesonMap24c.Thm78Conc N ∨ ∃ a b, Erdos634.Draft.LaczFormal.TileAngles D a b (Real.pi / 2) ∧ Erdos634.Draft.TheoremPConditional.TgtAngles D b b (2 * a) ∧ Erdos634.Draft.TheoremPConditional.IrrPi a ∧ Even N ∧ ¬∃ k, N = 2 * k ^ 2
```

`Erdos634.BeesonMap36.thm78_real_full` in `lean/Erdos634/Draft/BeesonMap36f.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hL : Erdos634.BeesonMap36.Lemma75iStmt
  hiso : ∃ i j, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j
  hne : ¬Erdos634.Draft.TheoremPConditional.Equilateral D
  ht : Erdos634.Draft.LaczFormal.TileAngles D α β (Real.pi / 2)
conclusion:
  Erdos634.BeesonMap24c.Thm78Conc N
definition:
  Erdos634.BeesonMap24c.Thm78Conc := fun N => (∃ k, N = k ^ 2) ∨ (∃ k, N = 2 * k ^ 2) ∨ (∃ k, N = 6 * k ^ 2) ∨ Even N ∧ ∃ x y, N = x ^ 2 + y ^ 2
```

### Theorem 7.10 (which N occur, right tile and isosceles target)

* Entry `I-T7.10`. Status: DONE. Statement read: internal read recorded.
* Assumptions and limits: Records: matched under the theorem's right-tile scope; the last sentence read on its own ('any tile') is false as a bare sentence (hand argument), and an older arXiv version of clause (ii) was corrected by the author.
* Witness: `Erdos634.Wk34.t710_iv_only_if_witness`
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.BeesonT710.thm710_i` in `lean/Erdos634/Draft/BeesonT710F.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hk : 0 < k
  hX : 0 < X
  hY : 0 < Y
conclusion:
  ∃ D, D.target = Erdos634.Draft.BeesonT710.ISO X Y hX hY ∧ ∃ (hx : 0 < X / ↑k) (hy : 0 < Y / ↑k), D.model = Erdos634.Draft.BeesonT710.Hm (X / ↑k) (Y / ↑k) hx hy
```

`Erdos634.Draft.BeesonT710.thm710_ii_if` in `lean/Erdos634/Draft/BeesonT710F.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hp : 0 < p
  hr : 0 < r
conclusion:
  ∃ X Y, ∃ (hX : 0 < X) (hY : 0 < Y), ∃ D, X = ↑p * √(↑p ^ 2 + ↑r ^ 2) ∧ Y = ↑r * √(↑p ^ 2 + ↑r ^ 2) ∧ X / Y = ↑p / ↑r ∧ D.target = Erdos634.Draft.BeesonT710.ISO X Y hX hY ∧ ∃ (hx : 0 < ↑p) (hy : 0 < ↑r), D.model = Erdos634.Draft.BeesonT710.Hm (↑p) (↑r) hx hy
```

`Erdos634.Wk32.t710_ii_only_if` in `lean/Erdos634/Draft/Wk32T710Print.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  ht : Erdos634.Draft.LaczFormal.TileAngles D α β (Real.pi / 2)
  hg : Erdos634.Draft.TheoremPConditional.TgtAngles D β β (2 * α)
  hsum : ∃ x y, N = 2 * (x ^ 2 + y ^ 2)
  hns : ¬∃ k, N = 2 * k ^ 2
conclusion:
  ∃ r p, N = 2 * (r ^ 2 + p ^ 2) ∧ 0 < p ∧ Real.tan β = ↑r / ↑p
```

`Erdos634.Draft.BeesonT710.thm710_iii` in `lean/Erdos634/Draft/BeesonT710F.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hk : 0 < k
conclusion:
  ∃ D, D.target.pts = ![Erdos634.CertCoord.mkPt 0 0, Erdos634.CertCoord.mkPt (↑k) 0, Erdos634.CertCoord.mkPt 0 ↑k] ∧ D.model.pts = ![Erdos634.CertCoord.mkPt 0 0, Erdos634.CertCoord.mkPt 1 0, Erdos634.CertCoord.mkPt 0 1]
```

`Erdos634.Draft.BeesonT710.thm710_iv` in `lean/Erdos634/Draft/BeesonT710H.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hk : 0 < k
  hs : 0 < s
  ht : 0 < t
  hst : s * s = 3 * (t * t)
conclusion:
  ∃ (hX : 0 < ↑k * s) (hY : 0 < 3 * (↑k * t)), ∃ D, D.target = Erdos634.Draft.BeesonT710.ISO (↑k * s) (3 * (↑k * t)) hX hY ∧ D.model = Erdos634.Draft.BeesonT710.Hm s t hs ht ∧ ↑k * s / (3 * (↑k * t)) = s / (3 * t)
```

`Erdos634.Wk32.t710_iv_only_if` in `lean/Erdos634/Draft/Wk32T710Print.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  ht : Erdos634.Draft.LaczFormal.TileAngles D α β (Real.pi / 2)
  hg : Erdos634.Draft.TheoremPConditional.TgtAngles D β β (2 * α)
  hne : ¬Erdos634.Draft.TheoremPConditional.Equilateral D
  hN6 : ∃ k, N = 6 * k ^ 2
conclusion:
  β = Real.pi / 6 ∧ α = Real.pi / 3
```

`Erdos634.Wk32.t710_v_printed` in `lean/Erdos634/Draft/Wk32T78Print.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hiso : ∃ i j, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j
  ht : Erdos634.Draft.LaczFormal.TileAngles D α β (Real.pi / 2)
conclusion:
  (∃ k, N = 2 * k ^ 2) ∨ (∃ x y, N = 2 * (x ^ 2 + y ^ 2)) ∨ (∃ k, N = k ^ 2) ∨ ∃ k, N = 6 * k ^ 2
```

### Theorem 8.1 (table of rational angle cases)

* Entry `I-T8.1`. Status: PARTIAL. Statement read: none recorded.
* Assumptions and limits: not extracted: the record cites no Lean declaration for this row (it refers to a table of the paper).
* Witness: none recorded

### Lemma 10.1

* Entry `I-L10.1`. Status: PARTIAL. Statement read: internal read recorded.
* Assumptions and limits: Records 2026-12-10: arithmetic for angle-count sums equal to pi (points inside a side). No dissection in the statement; the corners of ABC are not covered.
* Witness: none recorded

`Erdos634.Draft.LaczFormal.RG.no_two_gamma_boundary` in `lean/Erdos634/Draft/LaczFormalBZL7f2.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hβ : β = Real.pi - 3 * α
  hα : ¬∃ r, α = ↑r * Real.pi
  h : ↑c0 * α + ↑c1 * β + ↑c2 * (2 * α) = Real.pi
conclusion:
  c1 ≤ 1 ∧ c2 ≤ 1
```

`Erdos634.Draft.LaczFormal.RG.boundary_vtype` in `lean/Erdos634/Draft/LaczFormalBZL7f2.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hβ : β = Real.pi - 3 * α
  hα : ¬∃ r, α = ↑r * Real.pi
  h : ↑c0 * α + ↑c1 * β + ↑c2 * (2 * α) = Real.pi
conclusion:
  c1 = 1 ∧ (c0 = 3 ∧ c2 = 0 ∨ c0 = 1 ∧ c2 = 1)
```

### Lemma 10.2 (vertex counting identity)

* Entry `I-L10.2`. Status: DONE-WITH-HYPOTHESIS. Statement read: none recorded.
* Assumptions and limits: Assumes gamma = 2 alpha, alpha not a rational multiple of pi, and the three target angles alpha, alpha, alpha+beta. l10_2_count is the abstract counting form.
* Witness: No full witness recorded: No real tiling satisfying the hypotheses is known or built; only an abstract (counting) instance is recorded.

`Erdos634.BeesonMap22e.l10_2_real` in `lean/Erdos634/Draft/BeesonMap22e.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hirr : ¬∃ r, Erdos634.BeesonMap22a.mA D 0 = ↑r * Real.pi
  hγ : Erdos634.BeesonMap22a.mA D 2 = 2 * Erdos634.BeesonMap22a.mA D 0
  hA0 : Erdos634.BeesonMap22a.tA D 0 = Erdos634.BeesonMap22a.mA D 0
  hA1 : Erdos634.BeesonMap22a.tA D 1 = Erdos634.BeesonMap22a.mA D 0
  hA2 : Erdos634.BeesonMap22a.tA D 2 = Erdos634.BeesonMap22a.mA D 0 + Erdos634.BeesonMap22a.mA D 1
conclusion:
  {v | Erdos634.BeesonMap22e.mm D ↑v = (0, 2, 3)}.card = {v | Erdos634.BeesonMap22e.mm D ↑v = (3, 1, 0)}.card + {v | Erdos634.BeesonMap22e.mm D ↑v = (4, 2, 1)}.card + 2 * {v | Erdos634.BeesonMap22e.mm D ↑v = (6, 2, 0)}.card + 1
```

`Erdos634.BeesonMap21c.l10_2_count` in `lean/Erdos634/Draft/BeesonMap21c.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hα : ¬∃ q, α = ↑q * Real.pi
  hv : ∀ (v : V), Erdos634.BeesonMap21c.angsum α (m v) = Real.pi ∨ Erdos634.BeesonMap21c.angsum α (m v) = 2 * Real.pi
  hA : ∑ v, (m v).1 + 3 = N
  hB : ∑ v, (m v).2.1 + 1 = N
  hG : ∑ v, (m v).2.2 = N
conclusion:
  {v | m v = (0, 2, 3)}.card = {v | m v = (3, 1, 0)}.card + {v | m v = (4, 2, 1)}.card + 2 * {v | m v = (6, 2, 0)}.card + 1
```

### Lemma 10.4 (essential segments)

* Entry `I-L10.4`. Status: PARTIAL. Statement read: none recorded (the record marks it unaudited).
* Assumptions and limits: Partial: a relation among the side lengths is derived for a maximal segment only when its two one-sided count vectors differ (the hypothesis of essential_segment_relation). Records: selecting such segments from the graphs of the paper is not formalised.
* Witness: none recorded
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.BeesonRF23.nu_orth` in `lean/Erdos634/Draft/BeesonRF23E.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  Erdos634.Draft.BeesonRF19.dotv (Erdos634.Draft.BeesonRF23.sidea D) (Erdos634.Draft.BeesonRF23.sideb D) (Erdos634.Draft.BeesonRF23.sidec D) (Erdos634.Draft.BeesonRF23.vS D S d - Erdos634.Draft.BeesonRF23.vS D S d.neg) = 0
```

`Erdos634.Draft.BeesonRF23.relation_of_nu` in `lean/Erdos634/Draft/BeesonRF23E.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hν : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0
  h : ↑x * a + ↑y * b + ↑z * c = 0
conclusion:
  (∃ j u v, 0 < j ∧ ↑j * a = ↑u * b + ↑v * c) ∨ (∃ j u v, 0 < j ∧ ↑j * b = ↑u * a + ↑v * c) ∨ ∃ j u v, 0 < j ∧ ↑j * c = ↑u * a + ↑v * b
```

`Erdos634.Draft.BeesonRF23.essential_segment_relation` in `lean/Erdos634/Draft/BeesonRF23E.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hess : Erdos634.Draft.BeesonRF23.vS D S d ≠ Erdos634.Draft.BeesonRF23.vS D S d.neg
conclusion:
  (∃ j u v, 0 < j ∧ ↑j * Erdos634.Draft.BeesonRF23.sidea D = ↑u * Erdos634.Draft.BeesonRF23.sideb D + ↑v * Erdos634.Draft.BeesonRF23.sidec D) ∨ (∃ j u v, 0 < j ∧ ↑j * Erdos634.Draft.BeesonRF23.sideb D = ↑u * Erdos634.Draft.BeesonRF23.sidea D + ↑v * Erdos634.Draft.BeesonRF23.sidec D) ∨ ∃ j u v, 0 < j ∧ ↑j * Erdos634.Draft.BeesonRF23.sidec D = ↑u * Erdos634.Draft.BeesonRF23.sidea D + ↑v * Erdos634.Draft.BeesonRF23.sideb D
```

`Erdos634.Draft.BeesonRF23.exists_maxSeg_edge` in `lean/Erdos634/Draft/BeesonRF23B.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  ∃ X Y, Erdos634.Draft.BeesonRF23.MaxSeg D X Y ∧ D.eSet e ⊆ segment ℝ X Y
```

`Erdos634.Draft.BeesonRF23.maxSeg_edge_unique` in `lean/Erdos634/Draft/BeesonRF23B.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hM : Erdos634.Draft.BeesonRF23.MaxSeg D X Y
  hM' : Erdos634.Draft.BeesonRF23.MaxSeg D X' Y'
  h : D.eSet e ⊆ segment ℝ X Y
  h' : D.eSet e ⊆ segment ℝ X' Y'
conclusion:
  segment ℝ X Y = segment ℝ X' Y'
```

`Erdos634.Draft.BeesonRF23.maxSeg_endpoints_vert` in `lean/Erdos634/Draft/BeesonRF23C.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  h : Erdos634.Draft.BeesonRF23.MaxSeg D X Y
conclusion:
  Erdos634.Draft.BeesonRF23.TileVert D X ∧ Erdos634.Draft.BeesonRF23.TileVert D Y
```

`Erdos634.Draft.BeesonRF23.edge_in_unique_maxSet` in `lean/Erdos634/Draft/BeesonRF23C.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  ∃! S, Erdos634.Draft.BeesonRF23.IsMaxSet D S ∧ D.eSet e ⊆ S
```

### Lemma 10.5 (boundary vertex lemma)

* Entry `I-L10.5`. Status: DONE-WITH-HYPOTHESIS. Statement read: none recorded.
* Assumptions and limits: Stated for tile angles with angle 1 = pi - 3 alpha and angle 2 = 2 alpha, alpha irrational; assumes a local fan at the vertex and the two boundary conditions on the first and last tile.
* Witness: `Erdos634.Draft.LaczFormal.RG.l10_5_local_witness`; Limited: Only a local model instance. The 1125-tile tiling (wit_1125_hyps) gives the tile-level hypotheses; the fan-level hypotheses are not witnessed. Caution (automatic text check): no listed witness has a dissection or tiling structure in its type (checked in Lean, through three levels of project definitions), although a listed theorem is about tilings. Such a declaration may state only a conclusion, an instance of part of the hypotheses, or hide the tiling inside a definition: read it and its proof before treating it as a witness.

`Erdos634.Draft.LaczFormal.RG.l10_5_real` in `lean/Erdos634/Draft/BeesonFan2L105.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hidx : ∀ (i : Fin N) (k k' : Fin 3), dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts ((idx i) k)) (D.model.pts ((idx i) k'))
  hidxA : ∀ (i : Fin N) (v : Fin 3), D.model.angleAt ((idx i) v) = (D.tile i).angleAt v
  hβ : D.model.angleAt 1 = Real.pi - 3 * D.model.angleAt 0
  hγ : D.model.angleAt 2 = 2 * D.model.angleAt 0
  hα : ¬∃ q, D.model.angleAt 0 = ↑q * Real.pi
  hac : Erdos634.Draft.LaczFormal.RG.slen D 0 ≠ Erdos634.Draft.LaczFormal.RG.slen D 2
  hbc : Erdos634.Draft.LaczFormal.RG.slen D 1 ≠ Erdos634.Draft.LaczFormal.RG.slen D 2
  hvert : ∃ j k, (D.tile j).pts k = Q
  hpT : pT ≠ 0
  hpe : F.pe () = (-pT.1, -pT.2)
  hqe : F.qe () = pT
  hfirst : ∀ (x : Erdos634.Draft.LaczFormal.RG.AtV D.toRegionDissection Q), Erdos634.Draft.LaczFormal.Graph.Par (F.p x) pT → Erdos634.Draft.LaczFormal.Graph.nsq (F.p x) = Erdos634.Draft.LaczFormal.RG.slen D 2 ^ 2
  hlast : ∀ (x : Erdos634.Draft.LaczFormal.RG.AtV D.toRegionDissection Q), Erdos634.Draft.LaczFormal.Graph.Par (F.q x) (-pT.1, -pT.2) → Erdos634.Draft.LaczFormal.Graph.nsq (F.q x) = Erdos634.Draft.LaczFormal.RG.slen D 0 ^ 2 ∨ Erdos634.Draft.LaczFormal.Graph.nsq (F.q x) = Erdos634.Draft.LaczFormal.RG.slen D 1 ^ 2
conclusion:
  Erdos634.Draft.LaczFormal.RG.BFanEdge D Q F 2 0 ∨ Erdos634.Draft.LaczFormal.RG.BFanEdge D Q F 2 1 ∨ Erdos634.Draft.LaczFormal.RG.BFanEdge D Q F 0 2 ∨ Erdos634.Draft.LaczFormal.RG.BFanEdge D Q F 1 2
```

`Erdos634.Draft.LaczFormal.RG.l10_5_real'` in `lean/Erdos634/Draft/BeesonFan2L105.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hidx : ∀ (i : Fin N) (k k' : Fin 3), dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts ((idx i) k)) (D.model.pts ((idx i) k'))
  hidxA : ∀ (i : Fin N) (v : Fin 3), D.model.angleAt ((idx i) v) = (D.tile i).angleAt v
  hβ : D.model.angleAt 1 = Real.pi - 3 * D.model.angleAt 0
  hγ : D.model.angleAt 2 = 2 * D.model.angleAt 0
  hα : ¬∃ q, D.model.angleAt 0 = ↑q * Real.pi
  hvert : ∃ j k, (D.tile j).pts k = Q
  hpT : pT ≠ 0
  hpe : F.pe () = (-pT.1, -pT.2)
  hqe : F.qe () = pT
  hfirst : ∀ (x : Erdos634.Draft.LaczFormal.RG.AtV D.toRegionDissection Q), Erdos634.Draft.LaczFormal.Graph.Par (F.p x) pT → Erdos634.Draft.LaczFormal.Graph.nsq (F.p x) = Erdos634.Draft.LaczFormal.RG.slen D 2 ^ 2
  hlast : ∀ (x : Erdos634.Draft.LaczFormal.RG.AtV D.toRegionDissection Q), Erdos634.Draft.LaczFormal.Graph.Par (F.q x) (-pT.1, -pT.2) → Erdos634.Draft.LaczFormal.Graph.nsq (F.q x) = Erdos634.Draft.LaczFormal.RG.slen D 0 ^ 2 ∨ Erdos634.Draft.LaczFormal.Graph.nsq (F.q x) = Erdos634.Draft.LaczFormal.RG.slen D 1 ^ 2
conclusion:
  Erdos634.Draft.LaczFormal.RG.BFanEdge D Q F 2 0 ∨ Erdos634.Draft.LaczFormal.RG.BFanEdge D Q F 2 1 ∨ Erdos634.Draft.LaczFormal.RG.BFanEdge D Q F 0 2 ∨ Erdos634.Draft.LaczFormal.RG.BFanEdge D Q F 1 2
```

`Erdos634.Draft.LaczFormal.RG.slen_ne_c` in `lean/Erdos634/Draft/BeesonFan2L105.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hβ : D.model.angleAt 1 = Real.pi - 3 * D.model.angleAt 0
  hγ : D.model.angleAt 2 = 2 * D.model.angleAt 0
  hα : ¬∃ q, D.model.angleAt 0 = ↑q * Real.pi
conclusion:
  Erdos634.Draft.LaczFormal.RG.slen D 0 ≠ Erdos634.Draft.LaczFormal.RG.slen D 2 ∧ Erdos634.Draft.LaczFormal.RG.slen D 1 ≠ Erdos634.Draft.LaczFormal.RG.slen D 2
```

### Lemma 10.6 (segment with a relation for the longest side)

* Entry `I-L10.6`. Status: PARTIAL. Statement read: none recorded (the record marks it unaudited).
* Assumptions and limits: Partial: gives only the three-way alternative of relations for a segment with unequal count vectors. Records: that the segment comes from the relevant graph, and the boundary clauses, are not proved here.
* Witness: none recorded
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.BeesonRF23.essential_segment_relation` in `lean/Erdos634/Draft/BeesonRF23E.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hess : Erdos634.Draft.BeesonRF23.vS D S d ≠ Erdos634.Draft.BeesonRF23.vS D S d.neg
conclusion:
  (∃ j u v, 0 < j ∧ ↑j * Erdos634.Draft.BeesonRF23.sidea D = ↑u * Erdos634.Draft.BeesonRF23.sideb D + ↑v * Erdos634.Draft.BeesonRF23.sidec D) ∨ (∃ j u v, 0 < j ∧ ↑j * Erdos634.Draft.BeesonRF23.sideb D = ↑u * Erdos634.Draft.BeesonRF23.sidea D + ↑v * Erdos634.Draft.BeesonRF23.sidec D) ∨ ∃ j u v, 0 < j ∧ ↑j * Erdos634.Draft.BeesonRF23.sidec D = ↑u * Erdos634.Draft.BeesonRF23.sidea D + ↑v * Erdos634.Draft.BeesonRF23.sideb D
```

`Erdos634.Draft.BeesonRF23.nu_orth` in `lean/Erdos634/Draft/BeesonRF23E.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  Erdos634.Draft.BeesonRF19.dotv (Erdos634.Draft.BeesonRF23.sidea D) (Erdos634.Draft.BeesonRF23.sideb D) (Erdos634.Draft.BeesonRF23.sidec D) (Erdos634.Draft.BeesonRF23.vS D S d - Erdos634.Draft.BeesonRF23.vS D S d.neg) = 0
```

### Theorem 10.7

* Entry `I-T10.7`. Status: DONE. Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: `Erdos634.Draft.ZhangRat10Wit107.beeson_thm107_tri_wit`; `Erdos634.Draft.BeesonRF18.thm107_printed_wit`
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.ZhangRat8Tri.beeson_thm107_tri` in `lean/Erdos634/Draft/ZhangRat8Tri.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hβ : D.model.angleAt 1 = Real.pi - 3 * D.model.angleAt 0
  hγ : D.model.angleAt 2 = 2 * D.model.angleAt 0
  hα : ¬∃ r, D.model.angleAt 0 = ↑r * Real.pi
  hT : Erdos634.Draft.TheoremPConditional.TgtAngles D (D.model.angleAt 0) (D.model.angleAt 0) (Real.pi - 2 * D.model.angleAt 0)
conclusion:
  ∃ r s, Erdos634.Draft.LaczFormal.RG.slen D.toRegion 0 = ↑r * Erdos634.Draft.LaczFormal.RG.slen D.toRegion 1 ∧ Erdos634.Draft.LaczFormal.RG.slen D.toRegion 2 = ↑s * Erdos634.Draft.LaczFormal.RG.slen D.toRegion 0
```

`Erdos634.Draft.LaczFormal.RG.beeson_thm107_proved` in `lean/Erdos634/Draft/LaczFormalBZL7h16.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hreg : D.region = P.carrier
  hβ : D.model.angleAt 1 = Real.pi - 3 * D.model.angleAt 0
  hγ : D.model.angleAt 2 = 2 * D.model.angleAt 0
  hα : ¬∃ r, D.model.angleAt 0 = ↑r * Real.pi
  hPang : ∀ (k : Fin M), P.angle (k + 1) = D.model.angleAt 0 ∨ P.angle (k + 1) = Real.pi - 2 * D.model.angleAt 0
  hk0 : P.angle (k0 + 1) = Real.pi - 2 * D.model.angleAt 0
  hkA : P.angle (kA + 1) = D.model.angleAt 0
conclusion:
  ∃ r s, Erdos634.Draft.LaczFormal.RG.slen D 0 = ↑r * Erdos634.Draft.LaczFormal.RG.slen D 1 ∧ Erdos634.Draft.LaczFormal.RG.slen D 2 = ↑s * Erdos634.Draft.LaczFormal.RG.slen D 0
```

`Erdos634.Draft.BeesonRF18.thm107_printed` in `lean/Erdos634/Draft/BeesonRF18B.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  h0 : D.model.angleAt (s 0) = α
  h1 : D.model.angleAt (s 1) = Real.pi - 3 * α
  h2 : D.model.angleAt (s 2) = 2 * α
  hα : ¬∃ r, α = ↑r * Real.pi
  hT : Erdos634.Draft.TheoremPConditional.TgtAngles D α α (Real.pi - 2 * α)
conclusion:
  ∃ r q, dist (D.model.pts (s 1)) (D.model.pts (s 2)) = ↑r * dist (D.model.pts (s 2)) (D.model.pts (s 0)) ∧ dist (D.model.pts (s 0)) (D.model.pts (s 1)) = ↑q * dist (D.model.pts (s 1)) (D.model.pts (s 2))
```

### Lemma 11.1 (side relation for the (alpha, beta, 2 alpha) tile)

* Entry `I-L11.1`. Status: DONE-WITH-HYPOTHESIS. Statement read: none recorded.
* Assumptions and limits: Assumes alpha irrational, TwoAlphaData for the model, and both base angles of the target equal to alpha.
* Witness: none recorded

`Erdos634.Draft.BeesonIsoL11Geo.l11_1_4` in `lean/Erdos634/Draft/BeesonIsoL11Geo.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hα : ¬∃ r, α = ↑r * Real.pi
  h : D.model.TwoAlphaData α a b c
  hA : D.target.angleAt 0 = α
  hB : D.target.angleAt 1 = α
conclusion:
  c ^ 2 = a ^ 2 + a * b ∧ D.target.oppLen 0 ^ 2 = ↑N * a * b
```

### Lemma 11.4 (area equation)

* Entry `I-L11.4`. Status: DONE-WITH-HYPOTHESIS. Statement read: none recorded.
* Assumptions and limits: Same hypotheses as I-L11.1 (one theorem covers both).
* Witness: none recorded

`Erdos634.Draft.BeesonIsoL11Geo.l11_1_4` in `lean/Erdos634/Draft/BeesonIsoL11Geo.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hα : ¬∃ r, α = ↑r * Real.pi
  h : D.model.TwoAlphaData α a b c
  hA : D.target.angleAt 0 = α
  hB : D.target.angleAt 1 = α
conclusion:
  c ^ 2 = a ^ 2 + a * b ∧ D.target.oppLen 0 ^ 2 = ↑N * a * b
```

### Lemma 11.5 (second area equation)

* Entry `I-L11.5`. Status: DONE-WITH-HYPOTHESIS. Statement read: none recorded.
* Assumptions and limits: Assumes alpha irrational, TwoAlphaData, both base angles alpha.
* Witness: none recorded

`Erdos634.Draft.BeesonIsoL11Geo.l11_5` in `lean/Erdos634/Draft/BeesonIsoL11Geo.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hα : ¬∃ r, α = ↑r * Real.pi
  h : D.model.TwoAlphaData α a b c
  hA : D.target.angleAt 0 = α
  hB : D.target.angleAt 1 = α
conclusion:
  D.target.oppLen 0 * D.target.oppLen 2 = ↑N * b * c ∧ D.target.oppLen 2 = c / a * D.target.oppLen 0
```

### Lemma 11.6

* Entry `I-L11.6`. Status: DONE-WITH-HYPOTHESIS. Statement read: internal read recorded.
* Assumptions and limits: Records 2026-12-10: assumes that N b is a square, which the paper derives from the tiling; the tiling, isosceles and irrationality hypotheses are absent (arithmetic core).
* Witness: none recorded

`Erdos634.Draft.BeesonIsoArith.l11_6` in `lean/Erdos634/Draft/BeesonIsoArith.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hN : 0 < N
  hb : 0 < b
  hsq : ∃ w, N * b = w ^ 2
conclusion:
  ∃ s u v, Squarefree s ∧ 0 < s ∧ N = u ^ 2 * s ∧ b = v ^ 2 * s ∧ s ∣ N ∧ s ∣ b
```

### Theorem 11.7

* Entry `I-T11.7`. Status: DONE. Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: `Erdos634.Draft.Wk86B.gamma2alpha_witness`
* Code credit: a listed module imports Lean code copied from M. Beeson's repositories (Apache-2.0; see the file headers and licence files).
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.Wk84B1.t11_7` in `lean/Erdos634/Draft/Wk84B1.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hγ : TriangleTiling.tileγ D = 2 * TriangleTiling.tileα D
  hirr : ¬∃ r, TriangleTiling.tileα D = ↑r * Real.pi
  hA : EuclideanGeometry.angle (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) = TriangleTiling.tileα D
  hC : EuclideanGeometry.angle (D.target.pts 1) (D.target.pts 2) (D.target.pts 0) = TriangleTiling.tileα D
conclusion:
  ¬Squarefree N
```

`Erdos634.Geometry.Row4.not_squarefree` in `lean/Erdos634/Draft/G2AFinal.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hα : ¬∃ r, α = ↑r * Real.pi
  h : D.model.TwoAlphaData α a b c
  hA : D.target.angleAt 0 = α
  hC : D.target.angleAt 1 = α
  hsq : Squarefree N
conclusion:
  False
```

### Lemma 11.8 (no tile edge across between two sides)

* Entry `I-L11.8`. Status: DONE-WITH-HYPOTHESIS. Statement read: none recorded (the record marks it unaudited).
* Assumptions and limits: Assumes alpha irrational, TwoAlphaData, base angles alpha, and a tile with one vertex inside each of the two named sides. Records: read literally, the printed statement fails at one corner, and one proof step is argued differently.
* Witness: `Erdos634.Draft.LaczFormal.RG.wit_1125_hyps`

`Erdos634.Draft.LaczFormal.RG.beeson_l11_8` in `lean/Erdos634/Draft/BeesonIso3j.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hα : ¬∃ r, α = ↑r * Real.pi
  h : D.model.TwoAlphaData α a b c
  hA : D.target.angleAt 0 = α
  hB : D.target.angleAt 1 = α
  hkE : (D.tile i0).pts kE = E
  hkF : (D.tile i0).pts kF = F
  hE : E ∈ openSegment ℝ (D.target.pts 0) (D.target.pts 2)
  hF : F ∈ openSegment ℝ (D.target.pts 1) (D.target.pts 2)
conclusion:
  False
```

`Erdos634.Draft.LaczFormal.RG.chord_no_tile` in `lean/Erdos634/Draft/BeesonIso3i.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hreg : C.region = P.carrier
  hidx : ∀ (i : Fin N) (k k' : Fin 3), dist ((C.tile i).pts k) ((C.tile i).pts k') = dist (C.model.pts ((idx i) k)) (C.model.pts ((idx i) k'))
  hidxA : ∀ (i : Fin N) (v : Fin 3), C.model.angleAt ((idx i) v) = (C.tile i).angleAt v
  hβ : C.model.angleAt 1 = Real.pi - 3 * C.model.angleAt 0
  hγ : C.model.angleAt 2 = 2 * C.model.angleAt 0
  hα : ¬∃ r, C.model.angleAt 0 = ↑r * Real.pi
  ht0 : 0 < t
  ht1 : t < 1
  ht0' : 0 < t'
  ht1' : t' < 1
  hE : E = (1 - t) • P.v i + t • P.v (i + 1)
  hF : F = (1 - t') • P.v (i + 1) + t' • P.v (i + 1 + 1)
  hB : P.angle (i + 1) = Real.pi - 2 * C.model.angleAt 0
  hkE : (C.tile i0).pts kE = E
  hkF : (C.tile i0).pts kF = F
  hrat : ∃ r s, Erdos634.Draft.LaczFormal.RG.slen C 0 = ↑r * Erdos634.Draft.LaczFormal.RG.slen C 1 ∧ Erdos634.Draft.LaczFormal.RG.slen C 2 = ↑s * Erdos634.Draft.LaczFormal.RG.slen C 0
  hrel : Erdos634.Draft.LaczFormal.RG.slen C 2 ^ 2 = Erdos634.Draft.LaczFormal.RG.slen C 0 ^ 2 + Erdos634.Draft.LaczFormal.RG.slen C 0 * Erdos634.Draft.LaczFormal.RG.slen C 1
  htri : Erdos634.Draft.LaczFormal.RG.slen C 1 < Erdos634.Draft.LaczFormal.RG.slen C 0 + Erdos634.Draft.LaczFormal.RG.slen C 2
conclusion:
  False
```

`Erdos634.Draft.LaczFormal.RG.chord_walk` in `lean/Erdos634/Draft/BeesonIso3g.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hreg : D.region = P.carrier
  ht0 : 0 < t
  ht1 : t < 1
  ht0' : 0 < t'
  hE : E = (1 - t) • P.v i + t • P.v (i + 1)
  hF : F = (1 - t') • P.v (i + 1) + t' • P.v (i + 1 + 1)
  hkE : (D.tile i0).pts kE = E
  hkF : (D.tile i0).pts kF = F
  hEF : E ≠ F
conclusion:
  ∃ LR, Erdos634.Draft.LaczFormal.RG.WalkR D (Erdos634.Draft.LaczFormal.Graph.toV2 (F - E)) E F LR ∧ LR ≠ []
```

`Erdos634.Draft.LaczFormal.RG.single_step_false` in `lean/Erdos634/Draft/BeesonIso3h.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hreg : C.region = P.carrier
  hidxA : ∀ (i : Fin N) (v : Fin 3), C.model.angleAt ((idx i) v) = (C.tile i).angleAt v
  hβ : C.model.angleAt 1 = Real.pi - 3 * C.model.angleAt 0
  hγ : C.model.angleAt 2 = 2 * C.model.angleAt 0
  hα : ¬∃ r, C.model.angleAt 0 = ↑r * Real.pi
  ht0 : 0 < t
  ht1 : t < 1
  ht0' : 0 < t'
  ht1' : t' < 1
  hE : E = (1 - t) • P.v i + t • P.v (i + 1)
  hF : F = (1 - t') • P.v (i + 1) + t' • P.v (i + 1 + 1)
  hEF : E ≠ F
  hB : P.angle (i + 1) = Real.pi - 2 * C.model.angleAt 0
  hvE : ∃ j k, (C.tile j).pts k = E
  hvF : ∃ j k, (C.tile j).pts k = F
  hS : Erdos634.Draft.LaczFormal.Graph.TriStep (C.tile jt) (Erdos634.Draft.LaczFormal.Graph.neg2 (Erdos634.Draft.LaczFormal.Graph.toV2 (F - E))) F E
conclusion:
  False
```

### Lemma 11.9 (tile on the base away from the corners)

* Entry `I-L11.9`. Status: DONE-WITH-HYPOTHESIS. Statement read: none recorded (the record marks it unaudited).
* Assumptions and limits: Assumes alpha irrational, TwoAlphaData, base angles alpha; the conclusion is stated through a polygon presentation of the target (see the type). Records: a different proof is used, because one step of the printed argument was not reproduced.
* Witness: `Erdos634.Draft.BeesonIsoL11Geo.wit_1125`; `Erdos634.Draft.LaczFormal.RG.wit_1125_hyps`; Limited: Erdos634.Draft.LaczFormal.RG.wit_1125_hyps states the hypotheses of the headline theorem beeson_l11_9 on a 1125-tile tiling (needs a Lean type check); the sub-lemmas with fan and convexity hypotheses are not covered.

`Erdos634.Draft.LaczFormal.RG.beeson_l11_9` in `lean/Erdos634/Draft/BeesonRF22H.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hα : ¬∃ r, α = ↑r * Real.pi
  h : D.model.TwoAlphaData α a b c
  hA : D.target.angleAt 0 = α
  hB : D.target.angleAt 1 = α
conclusion:
  ∃ P j, P.carrier = D.target.carrier ∧ (P.v j = D.target.pts 0 ∧ P.v (j + 1) = D.target.pts 1 ∨ P.v j = D.target.pts 1 ∧ P.v (j + 1) = D.target.pts 0) ∧ ∀ (L1 L2 : List (Fin N × Erdos634.Geometry.Plane × Erdos634.Geometry.Plane)) (e : Fin N × Erdos634.Geometry.Plane × Erdos634.Geometry.Plane), Erdos634.Draft.LaczFormal.RG.WalkT D.toRegion.toRegionDissection (Erdos634.Draft.LaczFormal.Graph.toV2 (P.e j)) (P.v j) (P.v (j + 1)) (L1 ++ e :: L2) → (L1 ≠ [] → ∀ (R : Erdos634.Geometry.Plane) (lam : ℝ) (gR : Fin 3), lam < 1 → R = (1 - lam) • P.v (j - 1) + lam • P.v j → (D.toRegion.tile e.1).pts gR = R → R ≠ e.2.1 → R ≠ e.2.2 → False) ∧ (L2 ≠ [] → ∀ (R : Erdos634.Geometry.Plane) (lam : ℝ) (gR : Fin 3), lam < 1 → R = (1 - lam) • P.v (j + 1 + 1) + lam • P.v (j + 1) → (D.toRegion.tile e.1).pts gR = R → R ≠ e.2.1 → R ≠ e.2.2 → False)
```

`Erdos634.Draft.BeesonRF22A.l119_x_ne_a` in `lean/Erdos634/Draft/BeesonRF22A.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hk : 2 ≤ k
  hkm : k < m
  hm2 : m < 2 * k
  hcop : IsCoprime k m
  hvw : 1 ≤ v + w
  h : ↑u * k ^ 2 + ↑v * (m ^ 2 - k ^ 2) + ↑w * (k * m) = k ^ 2
conclusion:
  False
```

`Erdos634.Draft.LaczFormal.RG.l11_9_poly` in `lean/Erdos634/Draft/BeesonRF22F.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hreg : C.region = P.carrier
  hidx : ∀ (i : Fin N) (k k' : Fin 3), dist ((C.tile i).pts k) ((C.tile i).pts k') = dist (C.model.pts ((idx i) k)) (C.model.pts ((idx i) k'))
  hidxA : ∀ (i : Fin N) (v : Fin 3), C.model.angleAt ((idx i) v) = (C.tile i).angleAt v
  hβ : C.model.angleAt 1 = Real.pi - 3 * C.model.angleAt 0
  hγ : C.model.angleAt 2 = 2 * C.model.angleAt 0
  hα : ¬∃ r, C.model.angleAt 0 = ↑r * Real.pi
  hab : Erdos634.Draft.LaczFormal.RG.slen C 0 ≠ Erdos634.Draft.LaczFormal.RG.slen C 1
  hac : Erdos634.Draft.LaczFormal.RG.slen C 0 ≠ Erdos634.Draft.LaczFormal.RG.slen C 2
  hbc : Erdos634.Draft.LaczFormal.RG.slen C 1 ≠ Erdos634.Draft.LaczFormal.RG.slen C 2
  ht : 0 < t
  hcop : kt.Coprime mt
  hlt : kt < mt
  hm2 : mt < 2 * kt
  ea : Erdos634.Draft.LaczFormal.RG.slen C 0 = t * ↑kt ^ 2
  eb : Erdos634.Draft.LaczFormal.RG.slen C 1 = t * (↑mt ^ 2 - ↑kt ^ 2)
  ec : Erdos634.Draft.LaczFormal.RG.slen C 2 = t * (↑kt * ↑mt)
  hi0 : P.angle (k + 1) = C.model.angleAt 0
  W : Erdos634.Draft.LaczFormal.RG.WalkT C.toRegionDissection (Erdos634.Draft.LaczFormal.Graph.toV2 (P.e (k + 1))) (P.v (k + 1)) (P.v (k + 1 + 1)) (L1 ++ e :: L2)
  hL1 : L1 ≠ []
  hl1 : lam < 1
  hR : R = (1 - lam) • P.v k + lam • P.v (k + 1)
  hRt : (C.tile e.1).pts gR = R
  hRX0 : R ≠ e.2.1
  hRX1 : R ≠ e.2.2
conclusion:
  False
```

`Erdos634.Draft.LaczFormal.RG.l11_9_poly_C` in `lean/Erdos634/Draft/BeesonRF22G.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hreg : C.region = P.carrier
  hidx : ∀ (i : Fin N) (k k' : Fin 3), dist ((C.tile i).pts k) ((C.tile i).pts k') = dist (C.model.pts ((idx i) k)) (C.model.pts ((idx i) k'))
  hidxA : ∀ (i : Fin N) (v : Fin 3), C.model.angleAt ((idx i) v) = (C.tile i).angleAt v
  hβ : C.model.angleAt 1 = Real.pi - 3 * C.model.angleAt 0
  hγ : C.model.angleAt 2 = 2 * C.model.angleAt 0
  hα : ¬∃ r, C.model.angleAt 0 = ↑r * Real.pi
  hab : Erdos634.Draft.LaczFormal.RG.slen C 0 ≠ Erdos634.Draft.LaczFormal.RG.slen C 1
  hac : Erdos634.Draft.LaczFormal.RG.slen C 0 ≠ Erdos634.Draft.LaczFormal.RG.slen C 2
  hbc : Erdos634.Draft.LaczFormal.RG.slen C 1 ≠ Erdos634.Draft.LaczFormal.RG.slen C 2
  ht : 0 < t
  hcop : kt.Coprime mt
  hlt : kt < mt
  hm2 : mt < 2 * kt
  ea : Erdos634.Draft.LaczFormal.RG.slen C 0 = t * ↑kt ^ 2
  eb : Erdos634.Draft.LaczFormal.RG.slen C 1 = t * (↑mt ^ 2 - ↑kt ^ 2)
  ec : Erdos634.Draft.LaczFormal.RG.slen C 2 = t * (↑kt * ↑mt)
  hi1 : P.angle (k + 1 + 1) = C.model.angleAt 0
  W : Erdos634.Draft.LaczFormal.RG.WalkT C.toRegionDissection (Erdos634.Draft.LaczFormal.Graph.toV2 (P.e (k + 1))) (P.v (k + 1)) (P.v (k + 1 + 1)) (L1 ++ e :: L2)
  hL2 : L2 ≠ []
  hl1 : lam < 1
  hR : R = (1 - lam) • P.v (k + 1 + 1 + 1) + lam • P.v (k + 1 + 1)
  hRt : (C.tile e.1).pts gR = R
  hRX0 : R ≠ e.2.1
  hRX1 : R ≠ e.2.2
conclusion:
  False
```

`Erdos634.Draft.BeesonRF22A.l119_arith_r` in `lean/Erdos634/Draft/BeesonRF22A.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hk : 2 ≤ k
  hkm : k < m
  hm2 : m < 2 * k
  hcop : IsCoprime k m
  hx : 0 < x
  hperm : l = k ^ 2 ∧ q = m ^ 2 - k ^ 2 ∧ n = k * m ∨ l = k ^ 2 ∧ q = k * m ∧ n = m ^ 2 - k ^ 2 ∨ l = m ^ 2 - k ^ 2 ∧ q = k ^ 2 ∧ n = k * m ∨ l = m ^ 2 - k ^ 2 ∧ q = k * m ∧ n = k ^ 2 ∨ l = k * m ∧ q = k ^ 2 ∧ n = m ^ 2 - k ^ 2 ∨ l = k * m ∧ q = m ^ 2 - k ^ 2 ∧ n = k ^ 2
  E1 : ↑k * s ^ 2 + ↑k * ↑x ^ 2 = ↑m * s * ↑x + ↑k * ↑l ^ 2
  E2 : ↑k * s ^ 2 + ↑k * (↑x + ↑q) ^ 2 = ↑m * s * (↑x + ↑q) + ↑k * ↑n ^ 2
conclusion:
  l = k ^ 2 ∧ x = k ^ 2 ∧ s = ↑k * ↑m ∧ q = m ^ 2 - k ^ 2 ∧ n = k * m ∨ l = m ^ 2 - k ^ 2 ∧ x = m ^ 2 - k ^ 2 ∧ q = k ^ 2 ∧ n = k * m
```

### Lemma 11.10 (number of tiles on the base)

* Entry `I-L11.10`. Status: DONE-WITH-HYPOTHESIS. Statement read: none recorded (the record marks it unaudited).
* Assumptions and limits: Assumes alpha irrational, TwoAlphaData, base angles alpha; existential in the polygon labelling (see the type). Records: one case of the printed proof is argued differently; the variant with the 2 pi/3 tile is not done.
* Witness: `Erdos634.Draft.LaczFormal.RG.wit_1125_hyps`

`Erdos634.Draft.LaczFormal.RG.beeson_l11_10` in `lean/Erdos634/Draft/BeesonIso5f.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hα : ¬∃ r, α = ↑r * Real.pi
  h : D.model.TwoAlphaData α a b c
  hA : D.target.angleAt 0 = α
  hB : D.target.angleAt 1 = α
conclusion:
  ∃ P j, P.carrier = D.target.carrier ∧ (P.v j = D.target.pts 0 ∧ P.v (j + 1) = D.target.pts 1 ∨ P.v j = D.target.pts 1 ∧ P.v (j + 1) = D.target.pts 0) ∧ ∀ (L : List (Fin N × Erdos634.Geometry.Plane × Erdos634.Geometry.Plane)), Erdos634.Draft.LaczFormal.RG.WalkT D.toRegion.toRegionDissection (Erdos634.Draft.LaczFormal.Graph.toV2 (P.e j)) (P.v j) (P.v (j + 1)) L → 4 ≤ L.length
```

`Erdos634.Draft.LaczFormal.RG.four_base` in `lean/Erdos634/Draft/BeesonIso5e.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hreg : C.region = P.carrier
  hidx : ∀ (i : Fin N) (k k' : Fin 3), dist ((C.tile i).pts k) ((C.tile i).pts k') = dist (C.model.pts ((idx i) k)) (C.model.pts ((idx i) k'))
  hidxA : ∀ (i : Fin N) (v : Fin 3), C.model.angleAt ((idx i) v) = (C.tile i).angleAt v
  hβ : C.model.angleAt 1 = Real.pi - 3 * C.model.angleAt 0
  hγ : C.model.angleAt 2 = 2 * C.model.angleAt 0
  hα : ¬∃ r, C.model.angleAt 0 = ↑r * Real.pi
  hPang : ∀ (k : Fin 3), P.angle (k + 1) = C.model.angleAt 0 ∨ P.angle (k + 1) = Real.pi - 2 * C.model.angleAt 0
  hab : Erdos634.Draft.LaczFormal.RG.slen C 0 ≠ Erdos634.Draft.LaczFormal.RG.slen C 1
  hac : Erdos634.Draft.LaczFormal.RG.slen C 0 ≠ Erdos634.Draft.LaczFormal.RG.slen C 2
  hbc : Erdos634.Draft.LaczFormal.RG.slen C 1 ≠ Erdos634.Draft.LaczFormal.RG.slen C 2
  ht : 0 < t
  hcop : kt.Coprime mt
  hlt : kt < mt
  hm2 : mt < 2 * kt
  ea : Erdos634.Draft.LaczFormal.RG.slen C 0 = t * ↑kt ^ 2
  eb : Erdos634.Draft.LaczFormal.RG.slen C 1 = t * (↑mt ^ 2 - ↑kt ^ 2)
  ec : Erdos634.Draft.LaczFormal.RG.slen C 2 = t * (↑kt * ↑mt)
  hi0 : P.angle (k + 1) = C.model.angleAt 0
  hi1 : P.angle (k + 1 + 1) = C.model.angleAt 0
  hBang : P.angle (k + 1 + 1 + 1) = Real.pi - 2 * C.model.angleAt 0
  hX1 : Erdos634.Draft.LaczFormal.RG.slen C 2 * dist (P.v (k + 1 + 1)) (P.v (k + 1 + 1 + 1)) = Erdos634.Draft.LaczFormal.RG.slen C 0 * dist (P.v (k + 1)) (P.v (k + 1 + 1))
  hX2 : Erdos634.Draft.LaczFormal.RG.slen C 2 * dist (P.v (k + 1 + 1 + 1)) (P.v (k + 1 + 1 + 1 + 1)) = Erdos634.Draft.LaczFormal.RG.slen C 0 * dist (P.v (k + 1)) (P.v (k + 1 + 1))
  W : Erdos634.Draft.LaczFormal.RG.WalkT C.toRegionDissection (Erdos634.Draft.LaczFormal.Graph.toV2 (P.e (k + 1))) (P.v (k + 1)) (P.v (k + 1 + 1)) L
conclusion:
  4 ≤ L.length
```

`Erdos634.Draft.LaczFormal.RG.base_ge_three` in `lean/Erdos634/Draft/BeesonIso4d.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hreg : C.region = P.carrier
  hidx : ∀ (i : Fin N) (k k' : Fin 3), dist ((C.tile i).pts k) ((C.tile i).pts k') = dist (C.model.pts ((idx i) k)) (C.model.pts ((idx i) k'))
  hidxA : ∀ (i : Fin N) (v : Fin 3), C.model.angleAt ((idx i) v) = (C.tile i).angleAt v
  hβ : C.model.angleAt 1 = Real.pi - 3 * C.model.angleAt 0
  hγ : C.model.angleAt 2 = 2 * C.model.angleAt 0
  hα : ¬∃ r, C.model.angleAt 0 = ↑r * Real.pi
  hac : Erdos634.Draft.LaczFormal.RG.slen C 0 < Erdos634.Draft.LaczFormal.RG.slen C 2
  hi0 : P.angle (k + 1) = C.model.angleAt 0
  hi1 : P.angle (k + 1 + 1) = C.model.angleAt 0
  W : Erdos634.Draft.LaczFormal.RG.WalkT C.toRegionDissection (Erdos634.Draft.LaczFormal.Graph.toV2 (P.e (k + 1))) (P.v (k + 1)) (P.v (k + 1 + 1)) L
conclusion:
  3 ≤ L.length
```

`Erdos634.Draft.LaczFormal.RG.two_tile_contra` in `lean/Erdos634/Draft/BeesonIso4c.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hreg : C.region = P.carrier
  hidx : ∀ (i : Fin N) (k k' : Fin 3), dist ((C.tile i).pts k) ((C.tile i).pts k') = dist (C.model.pts ((idx i) k)) (C.model.pts ((idx i) k'))
  hidxA : ∀ (i : Fin N) (v : Fin 3), C.model.angleAt ((idx i) v) = (C.tile i).angleAt v
  hβ : C.model.angleAt 1 = Real.pi - 3 * C.model.angleAt 0
  hγ : C.model.angleAt 2 = 2 * C.model.angleAt 0
  hα : ¬∃ r, C.model.angleAt 0 = ↑r * Real.pi
  hac : Erdos634.Draft.LaczFormal.RG.slen C 0 < Erdos634.Draft.LaczFormal.RG.slen C 2
  hi0 : P.angle (k + 1) = C.model.angleAt 0
  hi1 : P.angle (k + 1 + 1) = C.model.angleAt 0
  hS1 : Erdos634.Draft.LaczFormal.Graph.TriStep (C.tile j1) (Erdos634.Draft.LaczFormal.Graph.toV2 (P.e (k + 1))) (P.v (k + 1)) Pm
  hS2 : Erdos634.Draft.LaczFormal.Graph.TriStep (C.tile j2) (Erdos634.Draft.LaczFormal.Graph.toV2 (P.e (k + 1))) Pm (P.v (k + 1 + 1))
  ht0 : 0 < t
  ht1 : t < 1
  hPm : Pm = (1 - t) • P.v (k + 1) + t • P.v (k + 1 + 1)
conclusion:
  False
```

### Lemma 11.11 (bound on tiles along a leg)

* Entry `I-L11.11`. Status: PARTIAL. Statement read: none recorded (the record marks it unaudited).
* Assumptions and limits: Partial: counting statements about abstract sets of tile indices. The geometric facts used (overlap of the two sets at most 2, and others) are hypotheses. The bounds obtained are weaker than the printed ones. Records: for one value N=19 the printed bound does not follow from this counting.
* Witness: No full witness recorded: The proved part is a counting statement about sets of tile indices; its geometric hypotheses are not shown on a real tiling.

`Erdos634.Draft.BeesonRF24B.count_nm` in `lean/Erdos634/Draft/BeesonRF24B.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hUV : (U ∩ V).card ≤ 2
  hZ : 3 ≤ Z.card
  hZU : Disjoint Z U
  hZV : Disjoint Z V
conclusion:
  U.card + V.card + 1 ≤ N
```

`Erdos634.Draft.BeesonRF24B.leg_counts` in `lean/Erdos634/Draft/BeesonRF24B.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hUV : (U ∩ V).card ≤ 2
  hZ : 3 ≤ Z.card
  hZU : Disjoint Z U
  hZV : Disjoint Z V
  hU : s1 + t1 ≤ U.card
  ht : s1 ≤ t1 + 1
  hs2 : s2 ≤ V.card
  hle : U.card ≤ V.card
conclusion:
  4 * s1 ≤ N + 1 ∧ 2 * s1 + s2 ≤ N ∧ (N % 2 = 0 → 4 * s1 ≤ N)
```

`Erdos634.Draft.BeesonRF24B.eq_case_arith_19` in `lean/Erdos634/Draft/BeesonRF24B.lean` (theorem; axioms: none)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  ∃ N s1 t1 n m, N = 19 ∧ 4 * s1 = N + 1 ∧ s1 ≤ t1 + 1 ∧ s1 + t1 = n ∧ n = m ∧ n + m + 1 = N
```

`Erdos634.Draft.BeesonRF27B.leg_counts_weak` in `lean/Erdos634/Draft/BeesonRF27B.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hUV : (U ∩ V).card ≤ 2
  hU : s1 + t1 ≤ U.card
  ht : s1 ≤ t1 + 1
  hs2 : s2 ≤ V.card
  hle : U.card ≤ V.card
conclusion:
  4 * s1 ≤ N + 4 ∧ 2 * s1 + s2 ≤ N + 3
```

`Erdos634.Draft.BeesonRF27B.three_corners_side_vertex` in `lean/Erdos634/Draft/BeesonRF27B.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hreg : D.region = P.carrier
  hidxA : ∀ (i : Fin N) (v : Fin 3), D.model.angleAt ((idx i) v) = (D.tile i).angleAt v
  hβ : D.model.angleAt 1 = Real.pi - 3 * D.model.angleAt 0
  hγ : D.model.angleAt 2 = 2 * D.model.angleAt 0
  hα : ¬∃ r, D.model.angleAt 0 = ↑r * Real.pi
  hvert : ∃ j k, (D.tile j).pts k = X
  hnint : X ∉ interior D.region
  hnc : ∀ (k : Fin M), X ≠ P.v (k + 1)
conclusion:
  Erdos634.Draft.LaczFormal.RG.cnt D idx X 1 = 1 ∧ Erdos634.Draft.LaczFormal.RG.cnt D idx X 0 + 2 * Erdos634.Draft.LaczFormal.RG.cnt D idx X 2 = 3
```

`Erdos634.Draft.BeesonRF27B.three_tiles_side_vertex` in `lean/Erdos634/Draft/BeesonRF27B.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hreg : D.region = P.carrier
  hidxA : ∀ (i : Fin N) (v : Fin 3), D.model.angleAt ((idx i) v) = (D.tile i).angleAt v
  hβ : D.model.angleAt 1 = Real.pi - 3 * D.model.angleAt 0
  hγ : D.model.angleAt 2 = 2 * D.model.angleAt 0
  hα : ¬∃ r, D.model.angleAt 0 = ↑r * Real.pi
  hvert : ∃ j k, (D.tile j).pts k = X
  hnint : X ∉ interior D.region
  hnc : ∀ (k : Fin M), X ≠ P.v (k + 1)
conclusion:
  3 ≤ {i | ∃ k, (D.tile i).pts k = X}.card
```

`Erdos634.Draft.BeesonRF27B.count_weak` in `lean/Erdos634/Draft/BeesonRF27B.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hUV : (U ∩ V).card ≤ 2
conclusion:
  U.card + V.card ≤ N + 2
```

### Lemma 11.12 (size bounds on the tile sides)

* Entry `I-L11.12`. Status: DONE-WITH-HYPOTHESIS. Statement read: none recorded.
* Assumptions and limits: Arithmetic statement; assumes 4(p+q+r) < N+1 (the content of Lemma 11.11, not proved geometrically) and the two side/area equations.
* Witness: `Erdos634.Draft.BeesonMap18c.wit_l11_12_full`; Limited: Arithmetic instance; the hypothesis taken from Lemma 11.11 is not derived geometrically.

`Erdos634.Draft.BeesonMap18c.l11_12_full` in `lean/Erdos634/Draft/BeesonMap18c.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hk : 0 < k
  hkm : k < m
  hcop : IsCoprime k m
  hN : 0 < N
  hp : 0 ≤ p
  hq : 0 ≤ q
  hr : 0 ≤ r
  hX : X = p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k)
  hA : X ^ 2 = N * k ^ 2 * (m ^ 2 - k ^ 2)
  h11 : 4 * (p + q + r) < N + 1
conclusion:
  k ^ 2 < m ^ 2 ∧ m ^ 2 - k ^ 2 < m ^ 2 ∧ m * k < m ^ 2 ∧ m ≤ N + (p - q) ^ 2 ∧ 16 * m < 16 * N + (N + 1) ^ 2 ∧ (16 * m) ^ 2 < (16 * N + (N + 1) ^ 2) ^ 2
```

`Erdos634.Draft.BeesonRow4B.l11_12_dvd` in `lean/Erdos634/Draft/BeesonRow4B.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hX : X = p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k)
  hA : X ^ 2 = N * k ^ 2 * (m ^ 2 - k ^ 2)
  hcop : IsCoprime k m
conclusion:
  m ∣ N + (p - q) ^ 2
```

### Lemma 11.13 (boundary decomposition of a side)

* Entry `I-L11.13`. Status: PARTIAL. Statement read: none recorded.
* Assumptions and limits: Partial: a longest-side edge on every side; a middle-side edge only on a side with an alpha angle at both ends. Records: the printed argument was followed only for the base.
* Witness: none recorded

`Erdos634.Draft.LaczFormal.RG.side_has_c_step` in `lean/Erdos634/Draft/LaczFormalBZL7h1.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hreg : D.region = P.carrier
  hidxA : ∀ (i : Fin N) (v : Fin 3), D.model.angleAt ((idx i) v) = (D.tile i).angleAt v
  hβ : D.model.angleAt 1 = Real.pi - 3 * D.model.angleAt 0
  hγ : D.model.angleAt 2 = 2 * D.model.angleAt 0
  hα : ¬∃ r, D.model.angleAt 0 = ↑r * Real.pi
  hPang : ∀ (k : Fin M), P.angle (k + 1) = D.model.angleAt 0 ∨ P.angle (k + 1) = Real.pi - 2 * D.model.angleAt 0
  W : Erdos634.Draft.LaczFormal.RG.WalkT D.toRegionDissection (Erdos634.Draft.LaczFormal.Graph.toV2 (P.e i)) (P.v i) (P.v (i + 1)) L
conclusion:
  ∃ e ∈ L, ∀ (k : Fin 3), (D.tile e.1).pts k = e.2.1 ∨ (D.tile e.1).pts k = e.2.2 → (idx e.1) k ≠ 2
```

`Erdos634.Draft.LaczFormal.RG.side_has_b_step` in `lean/Erdos634/Draft/BeesonIso2b.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hreg : D.region = P.carrier
  hidxA : ∀ (i : Fin N) (v : Fin 3), D.model.angleAt ((idx i) v) = (D.tile i).angleAt v
  hβ : D.model.angleAt 1 = Real.pi - 3 * D.model.angleAt 0
  hγ : D.model.angleAt 2 = 2 * D.model.angleAt 0
  hα : ¬∃ r, D.model.angleAt 0 = ↑r * Real.pi
  hPang : ∀ (k : Fin M), P.angle (k + 1) = D.model.angleAt 0 ∨ P.angle (k + 1) = Real.pi - 2 * D.model.angleAt 0
  hi0 : P.angle i = D.model.angleAt 0
  hi1 : P.angle (i + 1) = D.model.angleAt 0
  W : Erdos634.Draft.LaczFormal.RG.WalkT D.toRegionDissection (Erdos634.Draft.LaczFormal.Graph.toV2 (P.e i)) (P.v i) (P.v (i + 1)) L
conclusion:
  ∃ e ∈ L, ∀ (k : Fin 3), (D.tile e.1).pts k = e.2.1 ∨ (D.tile e.1).pts k = e.2.2 → (idx e.1) k ≠ 1
```

### Lemma 11.14 (finitely many candidate tiles for given N)

* Entry `I-L11.14`. Status: DONE-WITH-HYPOTHESIS. Statement read: none recorded.
* Assumptions and limits: The finite set is defined arithmetically; that a tiling lands in it assumes the conditions of Lemmas 11.2, 11.11 (and 11.13 in the sharper version) as explicit hypotheses that are not derived from a tiling.
* Witness: `Erdos634.Draft.BeesonMap18f.wit_pbt_20`; `Erdos634.Draft.BeesonMap18g.wit_pbtw_20`; Limited: Arithmetic instance; the geometric hypotheses (from Lemmas 11.2, 11.11) are not proved.

`Erdos634.Draft.BeesonMap18f.l11_14` in `lean/Erdos634/Draft/BeesonMap18f.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  ∃ Δ R, ∀ (k m p q r u v w : ℤ), Erdos634.Draft.BeesonMap18f.pbt ↑N (k, m, p, q, r, u, v, w) → (k ^ 2, m ^ 2 - k ^ 2, m * k) ∈ Δ ∧ ((p, q, r), u, v, w) ∈ R (k ^ 2, m ^ 2 - k ^ 2, m * k)
```

`Erdos634.Draft.BeesonMap18f.l11_14_of_tiling` in `lean/Erdos634/Draft/BeesonMap18f.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  h112 : 0 < k ∧ k < m ∧ m < 2 * k ∧ k.gcd m = 1
  h1111 : 4 * (p + q + r) < ↑N + 1 ∧ 0 ≤ p
  h1113 : 1 ≤ q ∧ 1 ≤ r
  h1112 : 16 * m < 16 * ↑N + (↑N + 1) ^ 2
  hu : 0 ≤ u
  hv : 0 ≤ v
  hw : 0 ≤ w
  hX : X = p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k)
  hA : X ^ 2 = ↑N * k ^ 2 * (m ^ 2 - k ^ 2)
  hY : Y = u * k ^ 2 + v * (m ^ 2 - k ^ 2) + w * (m * k)
  hXY : X * Y = ↑N * (m ^ 2 - k ^ 2) * (m * k)
conclusion:
  (k, m, p, q, r, u, v, w) ∈ Erdos634.Draft.BeesonMap18f.btFinset N
```

`Erdos634.Draft.BeesonMap18f.pbt_finite` in `lean/Erdos634/Draft/BeesonMap18f.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  {x | Erdos634.Draft.BeesonMap18f.pbt (↑N) x}.Finite
```

`Erdos634.Draft.BeesonMap18f.btFinset` in `lean/Erdos634/Draft/BeesonMap18f.lean` (def; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  Finset (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)
```

`Erdos634.Draft.BeesonMap18g.l11_14_w` in `lean/Erdos634/Draft/BeesonMap18g.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  ∃ Δ R, ∀ (k m p q r u v w : ℤ), Erdos634.Draft.BeesonMap18g.pbtw ↑N (k, m, p, q, r, u, v, w) → (k ^ 2, m ^ 2 - k ^ 2, m * k) ∈ Δ ∧ ((p, q, r), u, v, w) ∈ R (k ^ 2, m ^ 2 - k ^ 2, m * k)
```

`Erdos634.Draft.BeesonMap18g.l11_14_of_tiling_w` in `lean/Erdos634/Draft/BeesonMap18g.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hN : 1 ≤ N
  h112 : 0 < k ∧ k < m ∧ m < 2 * k ∧ k.gcd m = 1
  h1111 : 4 * (p + q + r) < ↑N + 1 ∧ 0 ≤ p
  hqr : 0 ≤ q ∧ 0 ≤ r
  h1112 : 16 * m < 16 * ↑N + (↑N + 1) ^ 2
  hu : 0 ≤ u
  hv : 0 ≤ v
  hw : 0 ≤ w
  hX : X = p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k)
  hA : X ^ 2 = ↑N * k ^ 2 * (m ^ 2 - k ^ 2)
  hY : Y = u * k ^ 2 + v * (m ^ 2 - k ^ 2) + w * (m * k)
  hXY : X * Y = ↑N * (m ^ 2 - k ^ 2) * (m * k)
conclusion:
  (k, m, p, q, r, u, v, w) ∈ Erdos634.Draft.BeesonMap18g.btFinsetW N
```

`Erdos634.Draft.BeesonMap18g.pbtw_finite` in `lean/Erdos634/Draft/BeesonMap18g.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  {x | Erdos634.Draft.BeesonMap18g.pbtw (↑N) x}.Finite
```

### Lemma 11.15 (decidability)

* Entry `I-L11.15`. Status: PARTIAL. Statement read: none recorded.
* Assumptions and limits: Partial: only correctness of a bounded search for the arithmetic boundary data. Decidability of the existence of a tiling is not formalised.
* Witness: none recorded

`Erdos634.Draft.BeesonMap18f.hasPBT_iff` in `lean/Erdos634/Draft/BeesonMap18f.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  Erdos634.Draft.BeesonMap18f.hasPBT N = true ↔ ∃ x, Erdos634.Draft.BeesonMap18f.pbt (↑N) x
```

### Lemma 11.17 (boundary tiling lemma)

* Entry `I-L11.17`. Status: DONE-WITH-HYPOTHESIS. Statement read: none recorded (the record marks it unaudited).
* Assumptions and limits: Assumes alpha irrational, TwoAlphaData, base angles alpha; the printed wording is formalised as the exclusion of one configuration of side walks. Records: four steps of the printed proof are argued differently; depends on the formalised rationality theorem (Theorem 10.7).
* Witness: none recorded

`Erdos634.Draft.LaczFormal.RG.beeson_l11_17` in `lean/Erdos634/Draft/LaczFormalREG8L1117M.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hα : ¬∃ r, α = ↑r * Real.pi
  h : D.model.TwoAlphaData α a b c
  hA : D.target.angleAt 0 = α
  hB : D.target.angleAt 1 = α
conclusion:
  ∃ P k, P.carrier = D.target.carrier ∧ (P.v (k + 1) = D.target.pts 0 ∧ P.v (k + 1 + 1) = D.target.pts 1 ∨ P.v (k + 1) = D.target.pts 1 ∧ P.v (k + 1 + 1) = D.target.pts 0) ∧ ∀ (L0 L1 L2 : List (Fin N × Erdos634.Geometry.Plane × Erdos634.Geometry.Plane)), Erdos634.Draft.LaczFormal.RG.WalkT D.toRegion.toRegionDissection (Erdos634.Draft.LaczFormal.Graph.toV2 (P.e (k + 1))) (P.v (k + 1)) (P.v (k + 1 + 1)) L0 → Erdos634.Draft.LaczFormal.RG.WalkT D.toRegion.toRegionDissection (Erdos634.Draft.LaczFormal.Graph.toV2 (P.e (k + 1 + 1))) (P.v (k + 1 + 1)) (P.v (k + 1 + 1 + 1)) L1 → Erdos634.Draft.LaczFormal.RG.WalkT D.toRegion.toRegionDissection (Erdos634.Draft.LaczFormal.Graph.toV2 (P.e k)) (P.v k) (P.v (k + 1)) L2 → Erdos634.Draft.LaczFormal.RG.cstepCount c L0 ≤ 2 → Erdos634.Draft.LaczFormal.RG.cstepCount c L1 = 1 → Erdos634.Draft.LaczFormal.RG.cstepCount c L2 = 1 → False
```

`Erdos634.Draft.LaczFormal.RG.l11_17_poly` in `lean/Erdos634/Draft/LaczFormalREG8L1117L.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  S : Erdos634.Draft.LaczFormal.RG.Ctx C P idx
  hX0 : P.angle (k + 1) = C.model.angleAt 0
  hX1 : P.angle (k + 1 + 1) = C.model.angleAt 0
  hBang : P.angle (k + 1 + 1 + 1) = Real.pi - 2 * C.model.angleAt 0
  W0 : Erdos634.Draft.LaczFormal.RG.WalkT C.toRegionDissection (Erdos634.Draft.LaczFormal.Graph.toV2 (P.e (k + 1))) (P.v (k + 1)) (P.v (k + 1 + 1)) L0
  W1 : Erdos634.Draft.LaczFormal.RG.WalkT C.toRegionDissection (Erdos634.Draft.LaczFormal.Graph.toV2 (P.e (k + 1 + 1))) (P.v (k + 1 + 1)) (P.v (k + 1 + 1 + 1)) L1
  W2 : Erdos634.Draft.LaczFormal.RG.WalkT C.toRegionDissection (Erdos634.Draft.LaczFormal.Graph.toV2 (P.e k)) (P.v k) (P.v (k + 1)) L2
  hlegs : dist (P.v (k + 1 + 1)) (P.v (k + 1 + 1 + 1)) = dist (P.v k) (P.v (k + 1))
  h0 : Erdos634.Draft.LaczFormal.RG.ccs C L0 ≤ 2
  h1 : Erdos634.Draft.LaczFormal.RG.ccs C L1 = 1
  h2 : Erdos634.Draft.LaczFormal.RG.ccs C L2 = 1
conclusion:
  False
```

### Theorem 11.18 (lower bound for one tile family)

* Entry `I-T11.18`. Status: DONE. Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: `Erdos634.Draft.Wk86B.gamma2alpha_witness`
* Code credit: a listed module imports Lean code copied from M. Beeson's repositories (Apache-2.0; see the file headers and licence files).

`Erdos634.Draft.Wk84B1.t11_18` in `lean/Erdos634/Draft/Wk84B1.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hγ : TriangleTiling.tileγ D = 2 * TriangleTiling.tileα D
  hirr : ¬∃ r, TriangleTiling.tileα D = ↑r * Real.pi
  hA : EuclideanGeometry.angle (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) = TriangleTiling.tileα D
  hC : EuclideanGeometry.angle (D.target.pts 1) (D.target.pts 2) (D.target.pts 0) = TriangleTiling.tileα D
conclusion:
  45 ≤ N
```

`Erdos634.Draft.BeesonRF24A.t1118_repaired` in `lean/Erdos634/Draft/BeesonRF24A.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hN1 : 16 ≤ N
  hN2 : N ≤ 44
  h20 : N ≠ 20
  h28 : N ≠ 28
  h36 : N ≠ 36
  h44 : N ≠ 44
  hk : k < m
  hm : m < 2 * k
  hg : k.gcd m = 1
  hr : 1 ≤ r
  hr' : 1 ≤ r'
  hq : 1 ≤ q ∨ 1 ≤ q'
  hs1 : 4 * (p + q + r) ≤ N + 1
  hs2 : 2 * (p + q + r) + (p' + q' + r') ≤ N
  hX : p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k) = p' * k ^ 2 + q' * (m ^ 2 - k ^ 2) + r' * (m * k)
  hA : (p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k)) ^ 2 = N * k ^ 2 * (m ^ 2 - k ^ 2)
conclusion:
  False
```

`Erdos634.Draft.BeesonRF24B.t1118_conditional` in `lean/Erdos634/Draft/BeesonRF24B.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hUV : (U ∩ V).card ≤ 2
  hZ : 3 ≤ Z.card
  hZU : Disjoint Z U
  hZV : Disjoint Z V
  hU : p + q + r + t1 ≤ U.card
  ht : p + q + r ≤ t1 + 1
  hs2 : p' + q' + r' ≤ V.card
  hle : U.card ≤ V.card
  hN1 : 16 ≤ N
  hN2 : N ≤ 44
  h20 : N ≠ 20
  h28 : N ≠ 28
  h36 : N ≠ 36
  h44 : N ≠ 44
  hk : k < m
  hm : m < 2 * k
  hg : k.gcd m = 1
  hr : 1 ≤ r
  hr' : 1 ≤ r'
  hq : 1 ≤ q ∨ 1 ≤ q'
  hX : p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k) = p' * k ^ 2 + q' * (m ^ 2 - k ^ 2) + r' * (m * k)
  hA : (p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k)) ^ 2 = N * k ^ 2 * (m ^ 2 - k ^ 2)
conclusion:
  False
```

`Erdos634.Draft.LaczFormal.RG.walk_l_last` in `lean/Erdos634/Draft/BeesonRF24C.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hcap : ∀ (U : Erdos634.Geometry.Plane), (∃ j k, (D.tile j).pts k = U) → Erdos634.Draft.LaczFormal.Graph.crs d (Erdos634.Draft.LaczFormal.Graph.toV2 (U - X0)) = 0 → Erdos634.Draft.LaczFormal.RG.cnt D idx U l ≤ 1
  W : Erdos634.Draft.LaczFormal.RG.WalkT D.toRegionDissection d X Y L
  a : L ≠ []
  a : Erdos634.Draft.LaczFormal.Graph.crs d (Erdos634.Draft.LaczFormal.Graph.toV2 (X - X0)) = 0
  a : ∀ e ∈ L, ∃ k, ((D.tile e.1).pts k = e.2.1 ∨ (D.tile e.1).pts k = e.2.2) ∧ (idx e.1) k = l
  a : ∀ (i : Fin N) (k : Fin 3), (D.tile i).pts k = X → (idx i) k = l → ∃ Z, Erdos634.Draft.LaczFormal.Graph.TriStep (D.tile i) d Z X
conclusion:
  ∃ e ∈ L, e.2.2 = Y ∧ Erdos634.Draft.LaczFormal.Graph.TriStep (D.tile e.1) d e.2.1 e.2.2 ∧ ∃ k, (D.tile e.1).pts k = Y ∧ (idx e.1) k = l
```

`Erdos634.Draft.LaczFormal.RG.walk_l_first` in `lean/Erdos634/Draft/BeesonRF24C.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hcap : ∀ (U : Erdos634.Geometry.Plane), (∃ j k, (D.tile j).pts k = U) → Erdos634.Draft.LaczFormal.Graph.crs d (Erdos634.Draft.LaczFormal.Graph.toV2 (U - X0)) = 0 → Erdos634.Draft.LaczFormal.RG.cnt D idx U l ≤ 1
  W : Erdos634.Draft.LaczFormal.RG.WalkT D.toRegionDissection d X Y L
  a : L ≠ []
  a : Erdos634.Draft.LaczFormal.Graph.crs d (Erdos634.Draft.LaczFormal.Graph.toV2 (X - X0)) = 0
  a : Erdos634.Draft.LaczFormal.RG.cnt D idx Y l = 0
  a : ∀ e ∈ L, ∃ k, ((D.tile e.1).pts k = e.2.1 ∨ (D.tile e.1).pts k = e.2.2) ∧ (idx e.1) k = l
conclusion:
  ∃ e ∈ L, e.2.1 = X ∧ Erdos634.Draft.LaczFormal.Graph.TriStep (D.tile e.1) d e.2.1 e.2.2 ∧ ∃ k, (D.tile e.1).pts k = X ∧ (idx e.1) k = l
```

`Erdos634.Draft.LaczFormal.RG.apex_same_tile` in `lean/Erdos634/Draft/BeesonRF24C.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hcap1 : ∀ (U : Erdos634.Geometry.Plane), (∃ j k, (D.tile j).pts k = U) → Erdos634.Draft.LaczFormal.Graph.crs d1 (Erdos634.Draft.LaczFormal.Graph.toV2 (U - A0)) = 0 → Erdos634.Draft.LaczFormal.RG.cnt D idx U l ≤ 1
  hcap2 : ∀ (U : Erdos634.Geometry.Plane), (∃ j k, (D.tile j).pts k = U) → Erdos634.Draft.LaczFormal.Graph.crs d2 (Erdos634.Draft.LaczFormal.Graph.toV2 (U - B0)) = 0 → Erdos634.Draft.LaczFormal.RG.cnt D idx U l ≤ 1
  W1 : Erdos634.Draft.LaczFormal.RG.WalkT D.toRegionDissection d1 A B L1
  W2 : Erdos634.Draft.LaczFormal.RG.WalkT D.toRegionDissection d2 B C L2
  hL1 : L1 ≠ []
  hL2 : L2 ≠ []
  hA : Erdos634.Draft.LaczFormal.Graph.crs d1 (Erdos634.Draft.LaczFormal.Graph.toV2 (A - A0)) = 0
  hB : Erdos634.Draft.LaczFormal.Graph.crs d2 (Erdos634.Draft.LaczFormal.Graph.toV2 (B - B0)) = 0
  hall1 : ∀ e ∈ L1, ∃ k, ((D.tile e.1).pts k = e.2.1 ∨ (D.tile e.1).pts k = e.2.2) ∧ (idx e.1) k = l
  hall2 : ∀ e ∈ L2, ∃ k, ((D.tile e.1).pts k = e.2.1 ∨ (D.tile e.1).pts k = e.2.2) ∧ (idx e.1) k = l
  hXA : ∀ (i : Fin N) (k : Fin 3), (D.tile i).pts k = A → (idx i) k = l → ∃ Z, Erdos634.Draft.LaczFormal.Graph.TriStep (D.tile i) d1 Z A
  hC : Erdos634.Draft.LaczFormal.RG.cnt D idx C l = 0
conclusion:
  ∃ j Z1 Z2, Erdos634.Draft.LaczFormal.Graph.TriStep (D.tile j) d1 Z1 B ∧ Erdos634.Draft.LaczFormal.Graph.TriStep (D.tile j) d2 B Z2
```

`Erdos634.Draft.BeesonRF27A.t1118_weak` in `lean/Erdos634/Draft/BeesonRF27A.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hN1 : 16 ≤ N
  hN2 : N ≤ 44
  h20 : N ≠ 20
  h28 : N ≠ 28
  h36 : N ≠ 36
  h44 : N ≠ 44
  hk : k < m
  hm : m < 2 * k
  hg : k.gcd m = 1
  hr : 1 ≤ r
  hr' : 1 ≤ r'
  hq : 1 ≤ q ∨ 1 ≤ q'
  hs1 : 4 * (p + q + r) ≤ N + 4
  hs2 : 2 * (p + q + r) + (p' + q' + r') ≤ N + 3
  hX : p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k) = p' * k ^ 2 + q' * (m ^ 2 - k ^ 2) + r' * (m * k)
  hA : (p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k)) ^ 2 = N * k ^ 2 * (m ^ 2 - k ^ 2)
conclusion:
  False
```

`Erdos634.Draft.BeesonRF27B.t1118_cond_weak` in `lean/Erdos634/Draft/BeesonRF27B.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hUV : (U ∩ V).card ≤ 2
  hU : p + q + r + t1 ≤ U.card
  ht : p + q + r ≤ t1 + 1
  hs2 : p' + q' + r' ≤ V.card
  hle : U.card ≤ V.card
  hN1 : 16 ≤ N
  hN2 : N ≤ 44
  h20 : N ≠ 20
  h28 : N ≠ 28
  h36 : N ≠ 36
  h44 : N ≠ 44
  hk : k < m
  hm : m < 2 * k
  hg : k.gcd m = 1
  hr : 1 ≤ r
  hr' : 1 ≤ r'
  hq : 1 ≤ q ∨ 1 ≤ q'
  hX : p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k) = p' * k ^ 2 + q' * (m ^ 2 - k ^ 2) + r' * (m * k)
  hA : (p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k)) ^ 2 = N * k ^ 2 * (m ^ 2 - k ^ 2)
conclusion:
  False
```

### Lemma 12.2 (segment lemma for the 2 pi/3 tile)

* Entry `I-L12.2`. Status: PARTIAL. Statement read: none recorded (the record marks it unaudited).
* Assumptions and limits: Partial: proved for an abstract fan of tiles at a vertex with the stated end conditions; the passage from the printed segment definition is not done.
* Witness: `Erdos634.Draft.BeesonL71.lemma122_tile_witness` (not checked); Limited: Only tile-level hypotheses are witnessed; the fan-level hypotheses are not witnessed at a real vertex.
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.BeesonL71.lemma122_fan_data` in `lean/Erdos634/Draft/BeesonRF18D.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hR : Erdos634.BeesonMap22a.mA D kR = 2 * Real.pi / 3
  hirr : ¬∃ q, Erdos634.BeesonMap22a.mA D (kR + 1) = ↑q * Real.pi
  hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2))
  hea : F.e a = Sum.inl s
  her : F.e (a + r) = Sum.inl t
  hsum : ∑ i ∈ Finset.range (r + 1), Erdos634.Draft.BeesonFan.fanW F (a + i) = Real.pi
  hreal : ∀ (i : ℕ), ∃ y, i ≤ r → F.e (a + i) = Sum.inl y
  hvs : ∃ k, (D.tile ↑s).pts k = V
  hend : Erdos634.Draft.LaczFormal.Graph.nsq (F.p s) ≠ c ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.q t) = c ^ 2 ∨ Erdos634.Draft.LaczFormal.Graph.nsq (F.p s) = c ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.q t) ≠ c ^ 2
conclusion:
  ∃ a r, ∃ j < r, ∃ y z, F.e (a + j) = Sum.inl y ∧ F.e (a + j + 1) = Sum.inl z ∧ (Erdos634.Draft.LaczFormal.Graph.nsq (F.q y) = c ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.p z) ≠ c ^ 2 ∨ Erdos634.Draft.LaczFormal.Graph.nsq (F.q y) ≠ c ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.p z) = c ^ 2)
```

`Erdos634.Draft.BeesonL71.lemma122_fan` in `lean/Erdos634/Draft/BeesonRF18D.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hR : Erdos634.BeesonMap22a.mA D kR = 2 * Real.pi / 3
  hirr : ¬∃ q, Erdos634.BeesonMap22a.mA D (kR + 1) = ↑q * Real.pi
  hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2))
  hs : Erdos634.Draft.LaczFormal.Graph.Par (F.p s) u
  ht : Erdos634.Draft.LaczFormal.Graph.Par (F.q t) (-u.1, -u.2)
  hvs : ∃ k, (D.tile ↑s).pts k = V
  hend : Erdos634.Draft.LaczFormal.Graph.nsq (F.p s) ≠ c ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.q t) = c ^ 2 ∨ Erdos634.Draft.LaczFormal.Graph.nsq (F.p s) = c ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.q t) ≠ c ^ 2
conclusion:
  ∃ a r, ∃ j < r, ∃ y z, F.e (a + j) = Sum.inl y ∧ F.e (a + j + 1) = Sum.inl z ∧ (Erdos634.Draft.LaczFormal.Graph.nsq (F.q y) = c ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.p z) ≠ c ^ 2 ∨ Erdos634.Draft.LaczFormal.Graph.nsq (F.q y) ≠ c ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.p z) = c ^ 2)
```

`Erdos634.Draft.BeesonL71.vertex_pattern_obt` in `lean/Erdos634/Draft/BeesonRF18C.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hv : ∃ k, (D.tile ↑x).pts k = V
  hR : Erdos634.BeesonMap22a.mA D kR = 2 * Real.pi / 3
  hang : (D.tile ↑x).localAngle V = Erdos634.BeesonMap22a.mA D g
  hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2))
conclusion:
  (g = kR → Erdos634.Draft.LaczFormal.Graph.nsq (F.p x) ≠ c ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.q x) ≠ c ^ 2) ∧ (g ≠ kR → Erdos634.Draft.LaczFormal.Graph.nsq (F.p x) = c ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.q x) ≠ c ^ 2 ∨ Erdos634.Draft.LaczFormal.Graph.nsq (F.q x) = c ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.p x) ≠ c ^ 2)
```

`Erdos634.Draft.BeesonL71.even_nonright_obt` in `lean/Erdos634/Draft/BeesonRF18C.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hab : α + β = Real.pi / 3
  hirr : ¬∃ q, α = ↑q * Real.pi
  h : ↑x * α + ↑y * β + ↑r * (2 * Real.pi / 3) = Real.pi
conclusion:
  Even (x + y)
```

`Erdos634.Draft.BeesonL71.legs_lt_c_obt` in `lean/Erdos634/Draft/BeesonRF18C.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hG : Erdos634.BeesonMap22a.mA D kG = 2 * Real.pi / 3
conclusion:
  dist (D.model.pts kG) (D.model.pts (kG + 1)) < dist (D.model.pts (kG + 1)) (D.model.pts (kG + 2)) ∧ dist (D.model.pts kG) (D.model.pts (kG + 2)) < dist (D.model.pts (kG + 1)) (D.model.pts (kG + 2))
```

### Theorem 12.5 (the 2 pi/3 tile has rational side ratios)

* Entry `I-T12.5`. Status: DONE-WITH-HYPOTHESIS. Statement read: none recorded.
* Assumptions and limits: Assumes alpha irrational, TwoPiThreeData, both base angles alpha. Conclusion: side lengths pairwise commensurable.
* Witness: Possibly vacuous: Records: the hypothesis on the target is unwitnessed; only the arithmetic part has an instance.
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.BeesonIso2a.beeson_t12_5` in `lean/Erdos634/Draft/BeesonIso2a.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hα : ¬∃ r, α = ↑r * Real.pi
  h : D.model.TwoPiThreeData α a b c
  hA : D.target.angleAt 0 = α
  hB : D.target.angleAt 1 = α
conclusion:
  Erdos634.Draft.LaczFormal.Thm21.Comm a b ∧ Erdos634.Draft.LaczFormal.Thm21.Comm a c
```

### Lemma 12.9 (side formulae, 2 pi/3 isosceles case)

* Entry `I-L12.9`. Status: DONE-WITH-HYPOTHESIS. Statement read: none recorded (the record marks it unaudited).
* Assumptions and limits: Assumes the target side lengths X, Y are integers in tile units and the tile sides are coprime integers; the geometric form also takes the cosine rule and two area identities as hypotheses.
* Witness: `Erdos634.Draft.BeesonMap19c.l12_9_wit`

`Erdos634.Draft.BeesonMap19c.l12_9_arith` in `lean/Erdos634/Draft/BeesonMap19c.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hb : 0 < b
  hc : 0 < c
  hN : 0 < N
  hrel : c ^ 2 = a ^ 2 + b ^ 2 + a * b
  hg : (a.gcd b).gcd c = 1
  harea : X ^ 2 * (2 * b + a) = N * b * c ^ 2
  hXY : X * Y = N * b * c
conclusion:
  2 * b + a ∣ N ∧ ∃ q m, N = (2 * b + a) * q ∧ q * b = m ^ 2 ∧ X = m * c ∧ Y = m * (2 * b + a)
```

`Erdos634.Draft.BeesonMap19c.l12_9_geo` in `lean/Erdos634/Draft/BeesonMap19c.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hb : 0 < b
  hc : 0 < c
  hN : 0 < N
  hrel : c ^ 2 = a ^ 2 + b ^ 2 + a * b
  hg : (a.gcd b).gcd c = 1
  hlaw : ↑a ^ 2 = ↑b ^ 2 + ↑c ^ 2 - 2 * ↑b * ↑c * Real.cos α
  harea : ↑X ^ 2 * Real.sin (2 * α) = ↑N * ↑b * ↑c * Real.sin α
  hs : Real.sin α ≠ 0
  hbase : ↑X * ↑Y * Real.sin α = ↑N * ↑b * ↑c * Real.sin α
conclusion:
  2 * b + a ∣ N ∧ ∃ q m, N = (2 * b + a) * q ∧ q * b = m ^ 2 ∧ X = m * c ∧ Y = m * (2 * b + a)
```

### Theorem 12.10 (lower bound for the 2 pi/3 isosceles case)

* Entry `I-T12.10`. Status: DONE. Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: `Erdos634.Draft.Wk86C.t12_10_hyps_witness`
* Code credit: a listed module imports Lean code copied from M. Beeson's repositories (Apache-2.0; see the file headers and licence files).
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.Wk84B1.t12_10` in `lean/Erdos634/Draft/Wk84B1.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hγ : TriangleTiling.tileγ D = 2 * Real.pi / 3
  hirr : ¬∃ r, TriangleTiling.tileα D = ↑r * Real.pi
  hA : EuclideanGeometry.angle (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) = TriangleTiling.tileα D
  hC : EuclideanGeometry.angle (D.target.pts 1) (D.target.pts 2) (D.target.pts 0) = TriangleTiling.tileα D
conclusion:
  33 ≤ N ∧ (N ≤ 200 → ∃ κ, ∃ (hκ : κ ≠ 0), ∃ a b c X Y, dist ((TriangleTiling.CongruentDissection.scale D κ hκ).model.pts 1) ((TriangleTiling.CongruentDissection.scale D κ hκ).model.pts 2) = ↑a ∧ dist ((TriangleTiling.CongruentDissection.scale D κ hκ).model.pts 2) ((TriangleTiling.CongruentDissection.scale D κ hκ).model.pts 0) = ↑b ∧ dist ((TriangleTiling.CongruentDissection.scale D κ hκ).model.pts 0) ((TriangleTiling.CongruentDissection.scale D κ hκ).model.pts 1) = ↑c ∧ dist ((TriangleTiling.CongruentDissection.scale D κ hκ).target.pts 0) ((TriangleTiling.CongruentDissection.scale D κ hκ).target.pts 1) = ↑X ∧ dist ((TriangleTiling.CongruentDissection.scale D κ hκ).target.pts 0) ((TriangleTiling.CongruentDissection.scale D κ hκ).target.pts 2) = ↑Y ∧ (N, (a, b, c), X, Y) ∈ Erdos634.Draft.Wk84B1.printedTable)
```

### Theorem 12.11

* Entry `I-T12.11`. Status: DONE. Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: `Erdos634.BeesonMap20a.iso_hyps_witness`
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.BeesonIsoT1211.beeson_12_11` in `lean/Erdos634/Draft/BeesonIsoT1211.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hα : Erdos634.Draft.TheoremPConditional.IrrPi α
  hm : D.model.TwoPiThreeData α a b c
  hA : D.target.angleAt 0 = α
  hB : D.target.angleAt 1 = α
conclusion:
  False
```

### Theorem 12.12 (finite candidate list for given N)

* Entry `I-T12.12`. Status: DONE-WITH-HYPOTHESIS. Statement read: none recorded.
* Assumptions and limits: Completeness assumes the target sides are integer multiples X, Y of the tile unit; the other half holds by construction of the list.
* Witness: none recorded
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.BeesonMap20c.delta12` in `lean/Erdos634/Draft/BeesonMap20c.lean` (def; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  Finset (ℕ × ℕ × ℕ × ℕ)
```

`Erdos634.BeesonMap20c.delta12_complete_geo` in `lean/Erdos634/Draft/BeesonMap20c.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  ht : 0 < t
  h : D.model.TwoPiThreeData α (t * ↑a) (t * ↑b) (t * ↑c)
  hA : D.target.angleAt 0 = α
  hB : D.target.angleAt 1 = α
  hX : D.target.oppLen 0 = t * ↑X
  hY : D.target.oppLen 2 = t * ↑Y
  hg : (a.gcd b).gcd c = 1
  hN : 0 < N
conclusion:
  (a, b, c, X) ∈ Erdos634.BeesonMap20c.delta12 N
```

### Theorem 7.10(i)

* Entry `I-T7.10(i)`. Status: NOT-APPLICABLE. Statement read: none recorded (the record marks it unaudited).
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: -
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.BeesonT710.thm710_i` in `lean/Erdos634/Draft/BeesonT710F.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hk : 0 < k
  hX : 0 < X
  hY : 0 < Y
conclusion:
  ∃ D, D.target = Erdos634.Draft.BeesonT710.ISO X Y hX hY ∧ ∃ (hx : 0 < X / ↑k) (hy : 0 < Y / ↑k), D.model = Erdos634.Draft.BeesonT710.Hm (X / ↑k) (Y / ↑k) hx hy
```

### Theorem 7.10(ii-if)

* Entry `I-T7.10(ii-if)`. Status: NOT-APPLICABLE. Statement read: none recorded (the record marks it unaudited).
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: -
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.BeesonT710.thm710_ii_if` in `lean/Erdos634/Draft/BeesonT710F.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hp : 0 < p
  hr : 0 < r
conclusion:
  ∃ X Y, ∃ (hX : 0 < X) (hY : 0 < Y), ∃ D, X = ↑p * √(↑p ^ 2 + ↑r ^ 2) ∧ Y = ↑r * √(↑p ^ 2 + ↑r ^ 2) ∧ X / Y = ↑p / ↑r ∧ D.target = Erdos634.Draft.BeesonT710.ISO X Y hX hY ∧ ∃ (hx : 0 < ↑p) (hy : 0 < ↑r), D.model = Erdos634.Draft.BeesonT710.Hm (↑p) (↑r) hx hy
```

### Theorem 7.10(iii)

* Entry `I-T7.10(iii)`. Status: NOT-APPLICABLE. Statement read: none recorded (the record marks it unaudited).
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: -
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.BeesonT710.thm710_iii` in `lean/Erdos634/Draft/BeesonT710F.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hk : 0 < k
conclusion:
  ∃ D, D.target.pts = ![Erdos634.CertCoord.mkPt 0 0, Erdos634.CertCoord.mkPt (↑k) 0, Erdos634.CertCoord.mkPt 0 ↑k] ∧ D.model.pts = ![Erdos634.CertCoord.mkPt 0 0, Erdos634.CertCoord.mkPt 1 0, Erdos634.CertCoord.mkPt 0 1]
```

### Theorem 7.10(iv)

* Entry `I-T7.10(iv)`. Status: NOT-APPLICABLE. Statement read: none recorded (the record marks it unaudited).
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: `Erdos634.Wk34.t710_iv_only_if_witness`
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.BeesonT710.thm710_iv` in `lean/Erdos634/Draft/BeesonT710H.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hk : 0 < k
  hs : 0 < s
  ht : 0 < t
  hst : s * s = 3 * (t * t)
conclusion:
  ∃ (hX : 0 < ↑k * s) (hY : 0 < 3 * (↑k * t)), ∃ D, D.target = Erdos634.Draft.BeesonT710.ISO (↑k * s) (3 * (↑k * t)) hX hY ∧ D.model = Erdos634.Draft.BeesonT710.Hm s t hs ht ∧ ↑k * s / (3 * (↑k * t)) = s / (3 * t)
```

`Erdos634.Wk32.t710_iv_only_if` in `lean/Erdos634/Draft/Wk32T710Print.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  ht : Erdos634.Draft.LaczFormal.TileAngles D α β (Real.pi / 2)
  hg : Erdos634.Draft.TheoremPConditional.TgtAngles D β β (2 * α)
  hne : ¬Erdos634.Draft.TheoremPConditional.Equilateral D
  hN6 : ∃ k, N = 6 * k ^ 2
conclusion:
  β = Real.pi / 6 ∧ α = Real.pi / 3
```

### Theorem 7.10(v)

* Entry `I-T7.10(v)`. Status: NOT-APPLICABLE. Statement read: none recorded (the record marks it unaudited).
* Assumptions: not extracted.
* Witness: -
