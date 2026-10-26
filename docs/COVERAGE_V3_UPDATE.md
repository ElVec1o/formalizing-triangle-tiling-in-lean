# Version 3.0: what is new, with status

Version 3.0 is a **snapshot of the work of 2026-10-26** on top of 2.0 (2026-10-25). It has not been through the final rebuild and the final audit round; those are planned for version 4.0. Every statement below is **NOTE/UNAUDITED** in the sense of the README: kernel-checked, statement match not confirmed by anyone outside the project. **No new statement carries the label VERIFIED (internal), and none carries a stronger label.** Several families have internal audit reports (project-internal AI readers); their verdicts are quoted as "SOUND WITH GAPS" (named closing tasks, no error found) and are not claims by an outside reader.

Credit for everything in this document: the mathematics is that of Beeson and Roșu (arXiv 2607.23453 v3, "Tiling a triangle into a prime number of congruent triangles"), Beeson, Laczkovich and Zhang (arXiv 2604.03609 v3, Erdős problem 633), Laczkovich (Discrete Math. 140 (1995)), Snover, Waiveris and Williams (Discrete Math. 91 (1991)), Beeson, Zhang, with thanks to Paliy and Herdt. The formalization is by Vico Bonfioli with AI assistance (see the README).

## 1. New module groups (counts are modules in the deposit, all under `Erdos634.Draft`)

| group | modules | what | dev-tree commits (added) |
|---|---|---|---|
| `L95C*` | 90 (+ `AllL95CC`) | Laczkovich 1995, Sections 2 and 3: the constructions for real angles (generic-angle layer), the pictures of Fig. 3 to 7 as Lean dissections, closing conditions, witnesses | 47 commits, `18f30d95` .. `7bd256b0` |
| `BRPFA`..`BRPFI`, `BRPFMain1` | 14 | Beeson-Roșu Lemmas 35, 36, 39, 40, Theorem 41 (v3 form), the case tree of Theorem 42, the cited inputs in prime-restricted form | `bf7b81e7` .. `989d0f3c`, `efcb6444` |
| `BRPFW4*` | 96 | printed Lemmas 32, 33, 34 for the tile with gamma = 2 alpha + beta; witnesses on real tilings (99, 126); controls; named blockers | 69 commits, `cc39ef98` .. `8ec248f1` |
| `BRPFApex*`, `BRPFOwn*` | 6 + 28 | Theorem 42 by a route that avoids three project theorems ("own route"), and the printed route for Theorems 37 and 41 (apex fan, corner tile, side counts), witnesses on the 44-tiling | `44a0c32f` .. `718949c7` |
| `BRPFX1`, `X2`, `X4` | 3 | witnesses for Lemmas 31, 34, 36, 39, Theorem 41 on real tilings (`BRPFX3` is NOT in the deposit, see section 6) | `74a2fbb9` .. `3b9034a2` |
| `W1L1`..`W1L5` | 6 | Beeson-Roșu Theorems 3, 4, 7c, 9 for every N (not only prime N), witnesses | `898b6c64` |
| `B633N*` | 30 | Erdős 633 paper (Beeson, Laczkovich, Zhang): Theorem 1, 3, Propositions 10, 13 to 17, 26 to 31, Theorem 32, Examples 6.1, 6.2, unconditional for every dissection | commits `c34fe779` .. `14867968` (see the dev-tree log) |
| `B633E*` | 7 | Propositions 19 to 22 by 2-isogeny descent (no elliptic-curve hypothesis) | `b25f3bc6` .. `7a9c839a` |
| audit-fix | 1 new (`RefineTilesTarget`) + 199 existing modules edited | comment-only edits (197 modules), `#print axioms` lines (2 modules), one new leaf file; see section 7 | `120bccbe`, `96446c24` and others |
| pre-existing dev modules now reached | 48 | `ThmC*`, `ThmD*`, `APrime*`, `W2E1*`, `FluxCRow5SideBridge`, `IntervalChain`, `PlacementCompletenessR`, `R126TilingBridge`: modules of the development tree that were not in 2.0 and are imported by the groups above | - |

Aggregates: `Erdos634.Draft.AllV3` (root) imports `AllV3a`, `AllV3b`, `AllV3c`; `AllV3Axioms.lean` (imported by no module) prints the axioms of 64 headline theorems and witnesses. Deposit totals: 3,194 modules in the closure (2,859 of 2.0, 335 new), plus the root. All numbers are from a script over the `import` lines of the development tree at commit 718949c7; the gate (the release gate) recomputes them.

## 2. Headline theorems and status

All Lean names are in the `Erdos634.Draft` namespace tree unless written otherwise. "Match" uses the 2.0 convention: F faithful, S stronger, W weaker, D differs. Label for every row: **NOTE/UNAUDITED**.

### 2a. Laczkovich, Discrete Math. 140 (1995), Sections 2 and 3 (module group `L95C*`)

Context: the existing 2.0 theorems `thm23_printed`, `thm24_printed`, `thm25_printed`, `thm26`, `dm140_thm33` prove the printed statements for rational tiles by the project's earlier machinery. The new group rebuilds **the constructions themselves** for arbitrary real angles, so that each printed figure is a Lean dissection, and records exactly when a picture closes.

| printed item | Lean (`Erdos634.L95C...`) | match / what is proved |
|---|---|---|
| Lemma 2.2 (ii) and (iii), all angles | `L22.lemma22ii_all_angles`, `L22.lemma22iii_all_angles`, `Strips.lemma22ii_strips_all_angles`, `Strips.lemma22iii_strips_all_angles`, mirror forms `lemma22ii_mirror`, `lemma22iii_mirror` | F; the strip case (legs cut into n parts) included; any homeomorphism, reflections included |
| Theorem 2.3 (Fig. 3), all alpha in (0, pi/3) | `fig3_all_alpha_tiling` | F; five pieces tile the triangle, Bernstein certificates on the last range |
| Theorem 2.4, first triple (Fig. 4) | `F4.fig4_all_angles` | F, all alpha |
| Theorem 2.4, Fig. 5 (1) (triangle I) | `F5iff.fig5_iff`; `fig5_negative_witness`, `fig5_boundary_witness` | **iff**: the six hull pieces are pairwise interior-disjoint iff N(2 sin(alpha/2)) >= 0 (alpha >= 38.2867 degrees); see `PRINTED_GAPS.md` item 53 |
| Theorem 2.5, Fig. 6 | `F6.fig6_all_angles` | F, all alpha, all l > 0 |
| Theorem 2.5, Fig. 7 second and fifth pictures | `S7iff.fig7s_iff`, `E7iff.fig7e_iff` | **iff** b <= a (alpha >= pi/6 for the second); repaired by alpha <-> beta (item 54) |
| Theorem 3.1 (pinwheel) | `PW.thm31_pinwheel` | explicit real dissection |
| Theorem 2.6 | `thm26_printed` | printed form; restricted range recorded (item 55) |
| Theorem 3.3 numbers | `thm33_k210_numbers`, `thm33_k210_not_admissible`, `thm33_admissible_iff` | arithmetic of the printed example (item 57) |
| bridges to `CongruentDissection` / `RatSimDiss` | `L95CBridge`, `L95CRatMain`, `L95CChart`, Fig*Br* modules | rational-tile consequences of the real-angle layer |

Internal audits: the internal audit of the L95C package: SOUND WITH GAPS; re-audit SOUND WITH MINOR GAPS (gaps G1, G2, G4 closed, residuals R1 to R9 named); page images of Fig. 4 to 7 re-read in the stage notes and the audits. Witness for each hypothesis block: the `Wit*` modules (`Wit21`, `Wit22i`, `Wit23`, `Wit24`, `Wit25`, `Wit26`, `Wit33`, `Wit34`, `IndexC`, `IndexC2`). **Honest limits:** the printed drawings are schematic, so every "the picture fails" statement is relative to the reading recorded in the module headers (points, tiles, angle labels), not a claim about the drawing; the piece sets of Fig. 5 (1) and 7 are readings. Not formalized: Stage D (a self-contained corrected picture for N < 0 without Beeson's Theorem 24, which the existing Lean already handles through `ratsim_iso_beeson`), the full Theorem 2.6 range of the proof.

### 2b. Beeson-Roșu, "Tiling a triangle into a prime number of congruent triangles" (arXiv 2607.23453 v3)

| printed item | Lean | file | status |
|---|---|---|---|
| Lemma 23 (v3 typo fix), Lemma 25 use | `lemma23_unique`, `lemma25` (existing) | `BeesonRowSect10` | DONE |
| Lemma 35 (equation (6) derived) | `BRPFC.lemma35_unc` | `BRPFC`, witness `BRPFCWit` | DONE, witnessed on the 44-tiling |
| Lemma 36 | `BRPFB.lemma36_v3` | `BRPFB` | DONE-WITH-HYPOTHESIS: extra `K*M < K^2 - M^2` (item 62); the full hypothesis set is hollow by Theorem 37 |
| Lemma 39, Theorem 41 (v3 form, alpha irrational) | `BRPFA.r_l39_v3`, `r_t41_v3`; witnesses `BRPFX1.real28_hyps`, `r_l39_on28`, `r_t41_on28` | `BRPFA`, `BRPFX1` | DONE, witnessed on the 28-tiling |
| Lemma 40 | `BRPFD.lemma40`; `BRPFDWit.hyps_witness`, `lemma40_applied`, `lemma40_neg_control` | `BRPFD` | DONE, witnessed, negative control |
| Lemma 31 | `BeesonFan8Full.lemma31_two_c_edges` (existing), witness `BeesonFan9.lemma31_hyps_witness` | - | printed hypotheses (i)-(v) plus the extra ordering a < b < c |
| Lemmas 32, 33 | `BRPFW4.printedL32`, `BRPFW4.printedL33` | `BRPFW4Bridge5`, `BRPFW4Bridge7` | for the tile (km, k^2 - m^2, k^2); statement changes made explicit (item 63); witnesses `BRPFW4S7.L33_on_99` (99-tiling, k = 2), `BRPFW4S7K3.L32_on_126` (126-tiling, k = 3); controls for most hypotheses |
| Lemma 34 | `BRPFW4.printedL34` (= `printedL34_of_cases l34Case1 l34Case3`), counts form `printedL34_counts` | `BRPFW4L34Final`, `BRPFW4Case1P`, `BRPFW4Case3P` | unconditional; both ends of the side assumed, as printed |
| Theorem 37 on the printed route | `BRPFOwn4n.thm37_printed` (from `printedL34`, apex fan `BRPFW4.apex_fan`, corner tile, side counts) | `BRPFOwn4a`..`4n`, `BRPFApex1`..`6` | NOTE/UNAUDITED; see the wording note below |
| Theorem 41 on the printed route | `BRPFOwn4o.r_t41_printed`, `r_t41_v3_printed` | `BRPFOwn4o` | as above |
| Theorems 3, 4, 7c, 9 for every N | `W1L2.w1_thm3`, `W1L1.w1_thm4`, `W1L1.w1_thm7c`, `W1L3.w1_thm9` | `W1L1`..`W1L5` | NOTE/UNAUDITED; printed form without a primality hypothesis; see Q-OWN-1 |
| Theorem 42, printed iff for prime N | `BRPFOwnExcl.prime_tilings_own_route`; exclusion half `own_exclusion`; converse `BRPFOwn1.prime_tilings_converse`; printed-route variant `BRPFOwn4p.prime_tilings_own_route_printed2`; the earlier `BRPFI.prime_tilings_paper_main_unconditional` | `BRPFOwnExcl`, `BRPFOwn1`, `BRPFOwn4p`, `BRPFI` | see the wording note below |

**Wording note for the "own route".** `prime_tilings_own_route` is a Lean proof of the printed statement of Theorem 42 whose dependency closure contains **none of** `theoremP_6`, `RWStatementProof.rwStatement`, `BaseBetaFullUnc.basebeta_full_unc` (checked in the development tree by a closure scan with positive controls; the scan programs `BRPFOwnDeps*` import the whole closure and are not in this deposit). It is **not** a formalization of the printed Beeson-Roșu proof. The printed route is formalized **only for Theorems 37 and 41 and for the leaves iso6, iso7, g1b** (`prime_tilings_own_route_printed2`, whose closure also avoids `thm37_j1` and `r_t41_unc`, and reaches `raStatement` through iso7). The other leaves of the case tree (iso2 to iso5, g1a, g2a to g2d, the equilateral case) are proved by the project's own machinery (the `Row*`, `ThmIsoFull`, `R8F2to4Bridge`, `F1FreeProof`, `Row5` modules), and the W1 inputs by the project's own formalization of Laczkovich Theorems 4.1 and 5.3, not by citation. `BRPFI.citedThm3` is obtained from `theoremP_6` and is circular with respect to the project route (flagged in its docstring). The hypotheses of the contradiction steps of the printed route (`ApexFanStmt`, `apex_fan`, the `thm37_*` statements) are unsatisfiable by Theorem 37 itself (they are proofs by contradiction); non-vacuity of the non-contradiction lemmas is shown on the real 44-tiling (`BRPFOwnWit9`, `BRPFOwnWit10`, `BRPFW4S7Pos.endW44`).

Internal audits: the internal audit of the BRPFW4 package and its read pass (four readers): SOUND, with the statement-strength item for `PrintedL34` found and fixed (item 63); the own-route audit: SOUND WITH GAPS (provenance wording, scan-file coverage, per-leaf witnesses); the printed-route audit: SOUND WITH GAPS (wording, witness, hygiene), closure scan axioms exactly `Classical.choice`, `propext`, `Quot.sound`. Nothing outside the project has read any of it.

**A remark on scope.** Theorem 42 is the statement that a prime N is a tile count of some triangle iff N = 2, N = 3 or N = 1 (mod 4); its exclusion half is the prime case of Erdős problem 634. This repository formalizes **Beeson and Roșu's theorem** (and, in the earlier modules, an independent route). The statements are NOTE/UNAUDITED and have not been checked by anyone outside the project. See the README for the sentence that states this.

### 2c. Beeson, Laczkovich, Zhang, "Solution of Erdős Problem 633" (arXiv 2604.03609 v3)

The statement skeleton of v3 is identical to the v2 numbering used by the 2.0 map (Theorem 1, Corollary 2, Theorem 3, ..., Theorem 32); no row moved.

| printed item | Lean | file | status |
|---|---|---|---|
| Propositions 19 to 22 | `B633EG.e19`..`e22` (2-isogeny descent, `B633EA`..`EG`) | `B633E*` | proved; no elliptic-curve hypothesis remains. The descent constants in Lean (B = 118, 207, 68, 39) differ from the hand proof notes; the Lean constants are the checked ones |
| Theorem 1 (iff), Theorem 3, Propositions 26, 27, 28, 30 | `B633EG.thm1_iff_unc`, `thm3_unc`, `prop26_unc`, `prop27_unc`, `prop28_unc`, `prop30_unc` | `B633EG` | unconditional for every `CongruentDissection` |
| Proposition 31 | `B633NC.prop31_unc` | `B633NC` | unconditional |
| Theorem 32, existence | `B633EG.thm32_exist1_unc`, `thm32_exist2_unc`; `B633NL7.thm32_exist2_noinc` (drops `hinc` by Niven) | `B633NL7` | |
| Theorem 32 (3) | `B633NL3` (rows `Row1`..`Row6`) | | "exactly one row" outside cases (1), (2); hypothesis "non-square" not needed |
| Examples 6.1, 6.2 | `B633NL5b.ex61_tiling_3575` (real tiling), `B633NL5.ex62_counts`, `ex62_not_R`, `B633NL8.ex61_exc`, `B633NL15.count_core`, `ex61_second_count_126720`, `ex61_second_count_form` | | 126720: only the count form (see blockers) |
| Theorem 3 hypotheses | `B633NL4b.thm3_witness` | | alternative (1) witnessed by 100 isosceles pieces; alternative (2) has no witness |

Witnesses: the real 143- and 28-tilings, N = 100 (isosceles), the 3575 tiling, two real dissections of the Example 6.1 target. Internal audits: the first internal audit of the 633 chain: SOUND for the listed rows; its re-audit: gaps G1 to G8 each SOUND or SOUND WITH NOTE; the chain stays SOUND WITH GAPS because the upstream chains (G9: `t10_dis`, `thm53_full`, `zhang_thm1_printed`, SWW existence cases, `reptile_SWW`, `side_walk_congruent`) were audited separately.

## 3. Axioms

* `#print axioms` for the headline names of each new family were run in the development tree by the audits: 48 + 31 names (L95C, plus 41 in the re-audit), 22 (BRPFOWN), the W4 and W1 headline names, 58 + 15 names (633), 23 + 11 + 1 names (upstream). **Every one prints exactly `propext`, `Classical.choice`, `Quot.sound`.**
* The audit-fix batch of the development tree: 329 theorems, all STANDARD.
* `AllV3Axioms.lean` repeats this for 64 names in the deposit; its output is part of the release gate (not yet run on the deposit).
* No `sorry`, `native_decide`, `admit`, `unsafe` or `axiom` in any code line (comment- and string-stripped scan) of the 534 modules that are new or changed since 2.0.

## 4. Witnesses (non-vacuity)

| statement | witness |
|---|---|
| Lemma 33 | 99-tiling scaled by 16, k = 2 (`BRPFW4S7.L33_on_99`); controls `L33_conclusion_fails_at_25`, `BRPFW4S7Ctl2` |
| Lemma 32 | 126-tiling, k = 3 (`BRPFW4S7K3.L32_on_126`, `trap126`, `no_eastB_126`); at k = 2 the window 1 <= r < s <= n < k is empty |
| Lemma 34 | `L34_witness_D99s`, `L34_witness_126`; controls `coprime_control_99`, `nogamma_control_twD`, `unit_control_99`, `P0_vertex_control_99`, `P1_vertex_control_99`, `north_control_99`, `endW_fails_base_126`, `endE_control_126` |
| hypothesis `L34Hyp` | `BRPFX4.l34hyp_44` (apex of the 44-tiling) |
| Lemma 40 | scaled 44-triangle, `BRPFDWit.hyps_witness` |
| Lemma 39, Theorem 41 (v3) | 28-tiling, alpha irrational via `lemma1_unconditional` |
| Lemma 36 residual | `BRPFX2.hkm_satisfiable` (28 tile), `hkm_not_derivable` (counterexample (M, K) = (2, 3)) |
| Lemma 31 | 143-tiling |
| Theorems 3, 4, 7c, 9 (W1L) | `W1L5` witnesses |
| Fig. 3 to 7, Theorem 3.1, Lemma 2.2 | `L95CWit*`, `L95CIndexC*`, explicit failure certificates `fig5_negative_witness`, `fig7e_negative_witness`, `fig7s_negative_witness` |
| Erdős 633 chain | 143, 28 tilings, N = 100, 3575 tiling, `ex61_exc` |

## 5. Named blockers and open questions (what is NOT done, and why)

| id | item | reason |
|---|---|---|
| B1 | Lemmas 32, 33: hypothesis "S is a side of T" alone | no control and no redundancy proof: a control would be a new tiling with an interior stopped run (e.g. a triangle cut by a cevian into two tiled triangles); none in the corpus (28, 44, 77, 84, 99, 126). Strongest proved statement `not_side_witness` (`BRPFW4S7Blockers`) |
| B2 | `hnoG` alone | strongest proved: `hnoG_forces_big_corner`; the ladder (similar triangle) violates it but is no counterexample; a mixed-orientation dissection with a corner >= gamma is needed, none in the corpus |
| B3 | `sector_dichotomyG`, `BEastG` at a five-tile vertex | both the lattice tile and the mirror tile fit the angle budget locally (`five_tile_vertex_forced`, `mirror_fits_budget`); no real tiling with such a vertex |
| B4 | Lemma 32, stop tile and `Tile1` on the 126-tiling | witness content only |
| B5 | Lemma 32, r = 0, hypothesis s <= n | redundant for r >= 1 (`BRPFW4S7Q.printedL32_noSN`), open for r = 0 |
| Q-OWN-1 | Theorem 9 "incommensurable" angles | the printed hypothesis does not literally cover one rational and two irrational angles; `W1L3.w1_thm9` assumes only that some angle is irrational and its case chain is exhaustive. Question to the authors |
| Fig. 11 | Example 6.1, count 126720 | existence with k = 48 not proved: Fig. 11 has no coordinates, the minimal-n Laczkovich construction needs scale at least 320 > 192; blocker: a scale-tracking Lemma 2.1/2.2 or explicit data. Lean proves `16 N = 55 q^2` and `N = 126720 iff target = 192 tile` |
| unrestricted Lemma P | Theorems 3, 4, 7c, 9 chain needs Laczkovich 5.3 smooth n >= 160 | done in `W1L*` by the project's own formalization; not separately audited |
| `BRPFX3` | collected witnesses for Theorems 19 to 22, 41 on real tilings | closure reaches 1,008 `Refl.*` search-certificate modules (and about 740 further modules): omitted from the deposit, see the release gate |
| `BRPFOwnWit2`, `4`, `5`, `All` | witnesses for the own-route leaves | same reason, omitted |
| `BRPFOwnDeps`, `Deps2`, `Deps3` | meta-programs that scan the constant closure | omitted (they import the whole own-route closure); results in the development tree only |
| Stage D | N < 0 without Beeson's Theorem 24 | not done, Lean covers the range through `ratsim_iso_beeson` |
| audits | none of the new families is outside-checked | owed: V1 to V4 gate for `BRPFW4*`, `L95C*`, `B633*` by an outside reader |

### Open questions to the authors of Beeson-Roșu (from `BRPFW4S7*`, not yet sent)

* Q-S7-1. Is "S is a side of T" essential in Lemmas 33 and 32? We could not build an interior-line counterexample (a stopped run of n < k c-edges off a side with a tile t0 on the ray) from the corpus tilings 28, 44, 77, 84, 99, 126, nor prove the lemma without it. The printed proof uses the target boundary for the frame; does it extend to a segment in the interior of T with a stop tile?
* Q-S7-2. Is the standing assumption "no tile has gamma at a vertex of T" needed beyond the two ends? We only know it holds automatically when every corner angle of T is < gamma; the ladder (T similar to the tile) violates it but is no counterexample.
* Q-S7-3. Lemma 32 for r = 0: the hypothesis s <= n is needed there because the stop tile (gamma at V) may have its b edge along S north. Does the printed proof exclude a stop tile with a b edge on S?
* Q-S7-4. Mirror reading: Tile1 with ||e|| = b/c, ||j0|| = c/b is numerically consistent (`mirror_assignment_law`); is the mirror reading a separate statement in the paper?
* Q-S7-5. The angle budget allows the mirror tile in the alpha sector of a five-tile vertex (`five_tile_vertex_forced`, `mirror_fits_budget`). Does the paper exclude it globally only? We found no real tiling with such a vertex.
