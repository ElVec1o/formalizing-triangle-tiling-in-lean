# Formalizing triangle tiling in Lean

Author: Vico Bonfioli. Version 2.0. Zenodo: DOI 10.5281/zenodo.23624587 (this version), concept DOI 10.5281/zenodo.23624586 (all versions).

A Lean 4 / Mathlib formalization of results on tilings of polygons and triangles by congruent (and similar)
triangles, mostly from the work of M. Laczkovich, M. Beeson, Beeson–Roșu, Beeson–Zhang, Zhang and
Snover–Waiveris–Williams. It grew out of work on Erdős problem 634 (can a triangle be cut into N congruent
triangles for prime N?), and the repository keeps only what the triangle-tiling theory needs. **The Erdős problem
itself is not claimed solved here, and nothing in this repository is a claim about it.**

## Status: read this first

* Every theorem in this repository is checked by the Lean kernel (the headline theorems print the axioms
  `propext`, `Classical.choice`, `Quot.sound` only; no `sorry`). Version 1.0 contained one `native_decide`, in
  `Draft/LaczFormalJunctionArith.lean` (not used by any headline theorem); it is replaced by `decide +kernel` in
  2.0, and a comment-stripped scan of every file of the deposit finds no `native_decide`. But **nothing has been reviewed by anyone outside the
  project**. A Lean theorem proves what its statement says; whether the statement is the printed theorem is
  exactly what the "match" labels record (F faithful, S stronger, W weaker, D differs).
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
* Build note. The deposit is **not rebuilt as a separate repository**. Every module was built in the author's
  development tree, one module at a time (memory), and the files here are copied from it. The modules new in 2.0 are
  collected in the aggregates `Erdos634.Draft.AllV2` (root, importing the eleven aggregates `AllV2a` to `AllV2k`;
  `AllV2k` holds the modules for Laczkovich 1990 Theorem 2); the aggregates of 1.0 (`AllLacz*`, `AllBeeson*`) are
  unchanged in role. The file `Erdos634/Draft/AllV2Axioms.lean`, which no module imports, prints the axioms of the
  nine headline theorems and of the new Theorem 2 theorems and is part of the deposit.
  Counts, computed over the `import` lines of the files of this deposit (roots: `Erdos634.lean`, which imports the
  1.0 aggregates and `AllV2`, plus `AllV2Axioms`): the deposit contains **2,860 `.lean` files** (2,859 under
  `lean/Erdos634/` and the root `lean/Erdos634.lean`), about 28 MiB of Lean source (28.3 MiB for the 2,876 files listed in `SHA256SUMS`,
  including documents and checksums), and every `import Erdos634...` in it resolves to a file of the deposit. Of the 2,859 modules under
  `lean/Erdos634/`, 1,810 are modules of 1.0 and 1,049 are new in 2.0. Of the 1,811 files of 1.0 that are kept
  (including the root), 1,387 are byte-identical to 1.0, 421 differ only in comments, and 3 differ in code
  (`Draft/AllLacz.lean` and `Draft/AllLaczCoverage.lean`, aggregates that gained imports, and
  `Draft/LaczFormalJunctionArith.lean`, see above). 23 files that 1.0 shipped but that no root imports are not in 2.0.
  A build of this repository by a third party has not been checked.
* The Beeson programme (arXiv 1206.2229, 1206.1974 and related papers) is **paused** pending feedback from the
  source authors; no further rows are being added for now. The census in `docs/COVERAGE_V2_UPDATE.md` is the state
  at the pause.

## Contents

| Path | What |
|---|---|
| `lean/` | Lean modules: `Erdos634/Draft/LaczFormal*`, `L1990*`, `LaczComb2V*`, `LaczDM140*`, `LaczDCG19*`, `Beeson*`, `Zhang*` and their import closure inside `Erdos634` (aggregates `AllLacz*`, `AllBeeson*`, `AllV2*`), and `AllV2Axioms.lean`. the rest of the development tree is **not** in the deposit; among the excluded modules are 87 `Beeson*` modules (60 of them `BeesonOther1811*`) and 17 `LaczFormalAxioms*` modules, which no root of the deposit imports |
| `lean/Erdos634.lean` | root module |
| `docs/VERIFIED.md` | the nine VERIFIED (internal) statements: printed statement, Lean name, match verdict, V1 to V4, caveats, exact limits |
| `docs/COVERAGE_V2_UPDATE.md` | census and open-items summary by paper, and what moved since 1.0 |
| `docs/COVERAGE_LACZKOVICH.md`, `COVERAGE_BEESON.md`, `COVERAGE_BEESON_ZHANG_BZ.md`, `COVERAGE_ZHANG.md` | row-by-row tables of version 1.0 (superseded in the counts by the update document; the row texts remain) |
| `docs/THM21_FIDELITY.md` | statement fidelity of `theorem21_unconditional` |
| `docs/PRINTED_GAPS.md` | printed gaps and slips found while formalizing (courtesy notes, not yet sent to the authors) |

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
dependency order, because a parallel build of this size exceeds ordinary memory. Intended entry points: `Erdos634.Draft.AllV2` (new modules of 2.0) and the 1.0 aggregates `AllLacz*`, `AllBeeson*`. The deposit includes 34 `Refl.*` modules of search certificates, as in 1.0 (25 of them are reached from `AllV2`), among them `Refl.DataE120` (1.3 MB, the largest file). **This deposit was not rebuilt separately.**

## Credit and disclosure

The mathematics is that of Laczkovich (Combinatorica 10 (1990); Discrete Math. 140 (1995); Discrete Comput. Geom.
19 (1998), 48 (2012)), Beeson (arXiv 1206.2229, 1206.1974, 1206.2228, 1206.2230, 1206.2231, 1811.09723, 1812.07014),
Beeson–Roșu, Beeson–Zhang (2604.01314, 2604.03609), Zhang (2512.22696), Snover–Waiveris–Williams (Discrete Math. 91
(1991)); thanks also to Paliy (prior work on the prime case and on tilings of specific sizes) and Herdt (equilateral
tilings used as controls) for related prior work and examples. AI assistance (Claude, Anthropic) was used in the
preparation of the proofs, the Lean files, the audits and the text; the Lean theorems are checked by the Lean
kernel, and the author is responsible for the contents.

## License
Text and docs: CC BY 4.0. Lean code: MIT. See `LICENSE`.
