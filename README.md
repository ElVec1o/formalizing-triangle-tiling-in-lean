# Formalizing triangle tiling in Lean

Author: Vico Bonfioli. Version 3.0 (a snapshot of 2026-10-26; version 4.0, after a final rebuild and a re-audit, is planned).

Archived on Zenodo: this version doi:10.5281/zenodo.23671483; all versions (concept DOI) doi:10.5281/zenodo.23624586; previous version 2.0 doi:10.5281/zenodo.23624587.

A Lean 4 / Mathlib formalization of results on tilings of polygons and triangles by congruent (and similar)
triangles, mostly from the work of M. Laczkovich, M. Beeson, Beeson–Roșu, Beeson–Zhang, Zhang and
Snover–Waiveris–Williams. It grew out of work on Erdős problem 634 (can a triangle be cut into N congruent
triangles for prime N?), and the repository keeps only what the triangle-tiling theory needs. **The Erdős problem
itself is not claimed solved here.** Version 3.0 formalizes Beeson and Roșu's theorem on prime tile counts (Theorem 42, which contains the prime case of the problem) as a theorem *of their paper*; see "New in 3.0" and the caveats there. All of it is internally checked only.

## Status: read this first

* Every theorem in this repository is checked by the Lean kernel (the headline theorems print the axioms
  `propext`, `Classical.choice`, `Quot.sound` only; no `sorry`). Version 1.0 contained one `native_decide`, in
  `Draft/LaczFormalJunctionArith.lean` (not used by any headline theorem); it is replaced by `decide +kernel` in
  2.0, and a comment-stripped scan of every file of the deposit finds no `native_decide`. But **nothing has been reviewed by anyone outside the
  project**. A Lean theorem proves what its statement says; whether the statement is the printed theorem is
  exactly what the "match" labels record (F faithful, S stronger, W weaker, D differs).
* New in 3.0 (2026-10-26 snapshot; details in `docs/COVERAGE_V3_UPDATE.md` and `docs/RELEASE_NOTES_v3.0.md`):
  Laczkovich, Discrete Math. 140 (1995), Sections 2 and 3, as Lean dissections for arbitrary real angles (modules `L95C*`);
  Beeson-Roșu, "Tiling a triangle into a prime number of congruent triangles" (arXiv 2607.23453 v3): printed Lemmas 32, 33, 34
  for the tile with gamma = 2 alpha + beta, Lemmas 35, 36, 39, 40, Theorems 3, 4, 7c, 9 for every N, and Theorem 42 for prime N
  (modules `BRPF*`, `W1L*`); Beeson-Laczkovich-Zhang, Erdős problem 633 (arXiv 2604.03609 v3), including Propositions 19 to 22
  by 2-isogeny descent (modules `B633*`). **All of this is NOTE/UNAUDITED. No new statement is labelled VERIFIED**, and nothing
  has been read by anyone outside the project. The "own route" to Theorem 42 (`BRPFOwnExcl.prime_tilings_own_route`) is a Lean proof
  free of three project theorems (`theoremP_6`, `rwStatement`, `basebeta_full_unc`); it is **not** a formalization of the printed
  Beeson-Roșu proof. The printed route is formalized only for Theorems 37 and 41 and the leaves iso6, iso7, g1b.
  `docs/PRINTED_GAPS.md` has 21 new items (53 to 73), each marked as a printed issue or as our note.
* New in 2.0: **nine statements carry the label VERIFIED (internal)**, listed in the table below and described
  in `docs/VERIFIED.md`. The label means: the printed statement, as written, is the Lean theorem, checked by
  (V1) comparison of the statement with the print, (V2) a `#print axioms` run, (V3) a reading of every definition
  reachable from the statement, and (V4) Lean witnesses showing the hypotheses are satisfiable. **All of these
  checks were made by project-internal readers (AI readers). No human outside the project has compared any of these
  statements with the print.** The label is therefore not an external verification, and it should be read as
  "ready for an outside reader", not as "confirmed".
* All other theorems remain **NOTE/UNAUDITED** (kernel-checked, statement-match not confirmed by an independent
  reader). Several have internal audit reports with the verdict "SOUND WITH GAPS" (named closing tasks, no error
  found); see the audit table below.
* Build note (3.0). The deposit is **not rebuilt as a separate repository**; the modules new in 3.0 are collected in `Erdos634.Draft.AllV3` (imports `AllV3a`, `AllV3b`, `AllV3c`), and `Erdos634/Draft/AllV3Axioms.lean` prints the axioms of 64 headline names. Gate result (development tree before the comment sanitization, Lean 4.30): `AllV3a`, `AllV3b`, `AllV3c`, `AllV3` and `AllV3Axioms` build without error and without `sorry`. Of the 64 names printed by `AllV3Axioms`, 60 depend on exactly `propext`, `Classical.choice`, `Quot.sound`, 3 on `propext` only and 1 on `propext` and `Quot.sound`: all standard, none on `sorryAx` or `ofReduceBool`. The sanitized (comment-only) files of this deposit were not recompiled. On the development tree (not part of this deposit) the full library aggregates `Erdos634.All`, `Erdos634.AllSpectrum` and `Erdos634.AllThreshold` also build, as does the witness aggregate `BRPFOwnWitAll` (which this deposit omits).
* Build note (2.0). The deposit is **not rebuilt as a separate repository**. Every module was built in the author's
  development tree, one module at a time (memory), and the files here are copied from it. The modules new in 2.0 are
  collected in the aggregates `Erdos634.Draft.AllV2` (root, importing the eleven aggregates `AllV2a` to `AllV2k`;
  `AllV2k` holds the modules for Laczkovich 1990 Theorem 2); the aggregates of 1.0 (`AllLacz*`, `AllBeeson*`) are
  unchanged in role. The file `Erdos634/Draft/AllV2Axioms.lean`, which no module imports, prints the axioms of the
  nine headline theorems and of the new Theorem 2 theorems and is part of the deposit.
  Counts, from a closure list computed over the `import` lines of the development tree (roots: the 1.0 roots and
  `AllV2`): 2,836 modules in the closure, of which 1,787 are in 1.0 and 1,049 are new in 2.0. The count of files
  in the deposit may differ (1.0 also shipped files outside this closure). A build of this repository by a third party has not been
  checked.
* The Beeson programme (arXiv 1206.2229, 1206.1974 and related papers) is **paused** pending feedback from the
  source authors, except for the Laczkovich 1995 constructions requested by Beeson, which are in 3.0. The census in `docs/COVERAGE_V2_UPDATE.md` is the state
  at the pause.

## Contents

| Path | What |
|---|---|
| `lean/` | Lean modules: `Erdos634/Draft/LaczFormal*`, `L1990*`, `LaczComb2V*`, `LaczDM140*`, `LaczDCG19*`, `Beeson*`, `Zhang*` and their import closure inside `Erdos634` (aggregates `AllLacz*`, `AllBeeson*`, `AllV2*`, `AllV3*`), `AllV2Axioms.lean` and `AllV3Axioms.lean`. 94 modules of the development tree are **not** in the deposit (77 `Beeson*`, of which 69 `BeesonOther1811*`, and 17 `LaczFormalAxioms*`), because their import closure reaches larger search certificates or another excluded module |
| `lean/Erdos634.lean` | root module |
| `docs/VERIFIED.md` | the nine VERIFIED (internal) statements: printed statement, Lean name, match verdict, V1 to V4, caveats, exact limits |
| `docs/COVERAGE_V2_UPDATE.md` | census and open-items summary by paper, and what moved since 1.0 |
| `docs/COVERAGE_LACZKOVICH.md`, `COVERAGE_BEESON.md`, `COVERAGE_BEESON_ZHANG_BZ.md`, `COVERAGE_ZHANG.md` | row-by-row tables of version 1.0 (superseded in the counts by the update document; the row texts remain) |
| `docs/THM21_FIDELITY.md` | statement fidelity of `theorem21_unconditional` |
| `docs/COVERAGE_V3_UPDATE.md` | what is new in 3.0: module groups, headline theorems with status, axioms, witnesses, named blockers, open questions |
| `docs/RELEASE_NOTES_v3.0.md` | release notes |
| `docs/PRINTED_GAPS.md` | printed gaps and slips found while formalizing, 73 items (52 of 2.0, 21 new), courtesy notes, not yet sent to the authors |

## Headline theorems

All Lean names are in the `Erdos634` namespace tree (the `Draft` modules under `Erdos634.Draft`).

### VERIFIED (internal), 9 statements

"VERIFIED (internal)" = printed statement as written is the Lean theorem, by V1 to V4, all checks by project-internal
AI readers; no outside review. Details and caveats: `docs/VERIFIED.md`.

| # | Source | Lean name | Note |
|---|---|---|---|
| 1 | Laczkovich, Combinatorica 10 (1990), Theorem 1 (all simple polygons, tiles arbitrary triangles) | `Laczkovich.L1990NC3.laczkovich1990_thm1_simplePolygon` (file `L1990NC3J`) | direction-coset clause is a strengthening; reflections allowed |
| 2 | Laczkovich, Discrete Math. 140 (1995), Theorem 4.1 | `Draft.LaczFormal4.thm41_sim` | reflections allowed (stronger) |
| 3 | Laczkovich, Discrete Math. 140 (1995), Theorem 5.1 | `Draft.LaczFormal.T51p.thm51_similar_printed` | rational angles as printed; clauses (iii)-(vii) rest on an AI reading of the page image |
| 4 | Laczkovich, DCG 48 (2012), Theorem 2.2 | `Laczkovich9z4.thm22` | reflections; no 180-degree vertices |
| 5 | Laczkovich, DCG 48 (2012), Theorem 2.4 | `Laczkovich9.thm24_2012_csym` | named witness for the hypotheses has a trivial conclusion; a second witness exists |
| 6 | Laczkovich, DCG 48 (2012), Theorem 3.4(ii) | `Laczkovich9.thm34ii_2012` | parts (i) and (iii) of Thm 3.4 are not covered |
| 7 | Laczkovich, Discrete Math. 140 (1995), Theorem 5.3 | `Laczkovich9.thm53_verbatim_fin` | finiteness of both class sets exposed |
| 8 | Laczkovich, DCG 19 (1998), Theorem 4 (true-vertex form) | `Draft.LaczFormal4E.thm4_true_vertices` (file `LaczDCG19T4N10`) | stronger than the print: explicit constant 19516038147265, ordered triples, no convexity |
| 9 | Laczkovich, Combinatorica 10 (1990), Theorem 2 (convex polygon, two vertices with coordinates in the cotangent field) | `Laczkovich.LaczComb2V.laczkovich1990_thm2_verbatim` (file `LaczComb2VH`); frame corollary `laczkovich1990_thm2_frame` (file `LaczComb2VWC`) | exact in the Cartesian frame; the print's coordinate-system remark is covered through a similarity frame with scaling; the witnesses satisfy the hypotheses but their conclusions are trivially true |

### Other headline theorems (NOTE/UNAUDITED unless stated)

| Source | Lean name (file) | Match |
|---|---|---|
| Laczkovich DCG 48 Thm 2.1 (nine conclusions for regular tilings of a convex polygon) | `LaczFormal.RG.theorem21_unconditional` (`LaczFormalThm21Final`) | F for the repaired theorem (see fidelity doc); not labelled VERIFIED, because the reading of the symmetric encodings in conclusions (i) and (v) is undecided |
| Laczkovich DCG 48 Thm 3.3 (equilateral target, iff) | `thm33_iff`, `thm33_only_if` | F, both directions |
| Laczkovich DM 140 Thm 4.2 (`s(T) <= 6`, finiteness) | `thm42` (`LaczFormalDM140Thm42D4`) | NOTE/UNAUDITED |
| Laczkovich DCG 19 Lemmas 9 to 13, printed system | `LaczDCG19L1013A`, `LaczDCG19L1013B` (`lemma10_print`, `lemma12_print`, `lemma13_print`) | bounds shift by n relative to the print on the exact class; hypotheses of Lemmas 12/13 not witnessed |
| Beeson Lemma 1 (H1), unconditional | `lemma1_unconditional` and wrappers | see map |
| Beeson–Zhang Thm 1.1 | `bz_thm11` | F |
| Beeson 1206.1974 Thm 10.7 | `BeesonRF18B.thm107_printed` (any labelling) | partial: relation content; figure cases not formalized |
| Beeson 1206.1974 Lemma 7.5 (i), irrational branch; (ii) | `BeesonL86E.lemma75iInputs'''_proved`, `BeesonL88D.lemma75ii_proved`, witness N = 10 | SOUND WITH GAPS (internal audit); rational branch separate |
| Beeson 1206.1974 Lemma 11.9, new argument | `BeesonRF22H.beeson_l11_9` | NOTE/UNAUDITED |
| Beeson 1206.2229 Lemmas 14, 15 | `BeesonRF19A.linkC_head_interior`, `BeesonRF20D.lemma15_degrees_a` | NOTE/UNAUDITED |
| Beeson–Zhang Lemmas 3.1, 3.2, 3.4 (degree step) | `BeesonRF21A.lemma31`, `lemma32`, `BeesonRF25C.lemma34_degrees` | conditional, see coverage update |
| Zhang Thm 1 | `zhang_thm1` (`ZhangThm1Full`) | see Zhang table |

Hypotheses are named in the statements; witnesses (non-vacuity) are listed per row in `docs/VERIFIED.md` and the
coverage tables.

## Internal audit rounds (all inside the project, none external)

| Round | Subject | Verdict |
|---|---|---|
| Thm 2.1 adversarial | `theorem21_unconditional` statement vs print | FAITHFUL, not vacuous |
| Case IIc, fresh audit | IIc chain / `iicNoKites_proved` | no error found |
| Laczkovich 5.1 adversarial | `lacz51_all` | SOUND WITH GAPS |
| Trust base | unread groups of the 5.1 closure | G1 SOUND, G2 SOUND WITH GAPS, G3 SOUND |
| H1 unconditional | `lemma1_unconditional` and 12 wrappers | axioms checked, no `sorry`/`native_decide` |
| Beeson Thm 17 / Lemma 37, 46 | algorithm, `lemma49` | SOUND |
| IVc rational bridge, corner cone | `ivc_rat_final`, `corner_cone`, `vw_star` | SOUND WITH GAPS |
| Laczkovich 1990 Thm 1 | statement, definitions, proof closure (three readers plus used-set readers) | SOUND WITH GAPS (documentation and read-depth items), no error; relabelled VERIFIED (internal) |
| Laczkovich 1990 Thm 2 | statement (two independent readers), definitions, witnesses | no error found; witnesses have trivially true conclusions, a non-trivial one was added later and is unread by a second reader; VERIFIED (internal) |
| DCG 19 Thm 4 | simple-polygon chain, second reader | SOUND WITH GAPS, no error; the one statement gap (k versus true vertices) closed by `thm4_true_vertices` |
| Beeson 1206.1974 Lemmas 7.1 to 7.5 (rounds 81 to 86), four readers | `lemma75iInputs'''_proved` and chain | SOUND WITH GAPS (scope, witness, read-depth), no error |
| Beeson map, fan layer, other papers | `BeesonMap*`, `BeesonFan*`, `BeesonOther*` | SOUND WITH GAPS, no error; three "refutation" wordings judged overstated and softened |
| Beeson 1811.09723 Thm 5 chain | `thm5_ge12_final` (in the development tree, **not in this deposit**) | SOUND WITH GAPS (the gaps are in our statement, narrower than the print) |

"SOUND WITH GAPS" means named closing tasks and no error found; none of these is a claim by an outside reader.

## Printed gaps

`docs/PRINTED_GAPS.md` lists points where a printed argument needed repair when formalized, stated neutrally with
what we needed instead. New in 2.0: several statements of Beeson's papers that fail on explicit tilings (the
tilings are Lean-checked), and further proof-level items. Not yet communicated to the authors.

## How to build

`lean/lean-toolchain`, `lean/lakefile.toml`, `lean/lake-manifest.json` are copied from the development tree
(Lean `leanprover/lean4:v4.30.0`, Mathlib `v4.30.0`). The development builds were done one module at a time in
dependency order, because a parallel build of this size exceeds ordinary memory. Intended entry points: `Erdos634.Draft.AllV3` (new modules of 3.0), `Erdos634.Draft.AllV2` (new modules of 2.0) and the 1.0 aggregates `AllLacz*`, `AllBeeson*`. Version 3.0 adds no `Refl.*` module; modules whose closure reaches the search certificates of the Beeson-Roșu witnesses (`BRPFX3`, `BRPFOwnWit2`, `4`, `5`, `All`) are not in the deposit. The closure includes 34 `Refl.*` modules of search certificates, as in 1.0 (25 of them are reached from `AllV2`), among them `Refl.DataE120` (1.3 MB). **This deposit was not rebuilt separately.**

## Credit and disclosure

The mathematics is that of Laczkovich (Combinatorica 10 (1990); Discrete Math. 140 (1995); Discrete Comput. Geom.
19 (1998), 48 (2012)), Beeson (arXiv 1206.2229, 1206.1974, 1206.2228, 1206.2230, 1206.2231, 1811.09723, 1812.07014),
Beeson–Roșu ("Tiling a triangle into a prime number of congruent triangles", arXiv 2607.23453, whose Theorem 42,
Lemmas 30 to 40 and Theorems 3, 4, 7, 9, 37, 41 are formalized here), Beeson–Laczkovich–Zhang (Erdős problem 633,
arXiv 2604.03609), Beeson–Zhang (2604.01314), Zhang (2512.22696), Snover–Waiveris–Williams (Discrete Math. 91
(1991)); thanks also to Paliy (prior work on the prime case, published before ours, and on tilings of specific
sizes) and Herdt (equilateral tilings used as controls) for related prior work and examples. The Laczkovich 1995
constructions of 3.0 were formalized at the request of M. Beeson.

How this was produced: an AI system (Claude, Anthropic) assisted in obtaining the proofs, the Lean files, the
audits and the text; the prompts, questions and research directions came from Vico Bonfioli, who is responsible
for the contents. The Lean theorems are checked by the Lean kernel; the statement-match checks, the audits and
the reading of printed pictures were made by project-internal AI readers, and no human outside the project has
reviewed them.

## License
Text and docs: CC BY 4.0. Lean code: MIT. See `LICENSE`.
