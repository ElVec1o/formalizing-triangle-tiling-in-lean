# Index: paper statements and Lean theorems

This index lists, for each statement of the formalized papers that the project tracks, the Lean declarations recorded for it. Read [CHECKING.md](CHECKING.md) before relying on any row. The mathematics belongs to the authors of the papers.

A machine-readable version with every declaration, file, axiom list, hypothesis and conclusion is [index.tsv](index.tsv).

## What the columns mean

**Status** is copied from the project's record of 2026-12-10 (the record of 2026-12-01 with the internal statement reads of 2026-12-10 applied; labels were only lowered or left). It is the project's own assessment.

| Status | Meaning |
|---|---|
| DONE | Recorded as formalized. It does **not** by itself say that anyone compared the Lean statement with the paper: see the column "Statement read". |
| DONE-WITH-HYPOTHESIS | Formalized with an extra assumption, or in a narrower form. |
| PARTIAL | Only part of the statement. |
| PRINT-FALSE-REPAIRED | The statement is false as stated; a corrected form is proved. |
| NOT-FORMALIZED | No Lean theorem for the statement (some entries have related declarations, such as a refutation or an arithmetic part). |
| NOT-APPLICABLE | Auxiliary entry: a definition, a library step or a companion entry. |
| OPEN-MATH | An open question. |

**Statement read** says what the project's status record and label tables for this entry show about a comparison of the Lean statement with the paper. "none recorded" means that those two records point to no such comparison; comparisons recorded elsewhere were not traced when this index was made, and none should be assumed. Every such read is internal to the project. **No person outside the project has checked any of these comparisons.** "VERIFIED (internal)" is a project label for an internal statement-match read; it is not an outside verification.

**Witness** names the declaration that the records give as showing that the hypotheses can be satisfied. "none recorded" means only that the record names none; it does not mean that none exists, and it does not show that the hypotheses are satisfiable. The index does not upgrade any witness claim, and a name in this column has been checked to exist, not to cover every hypothesis.

**Axioms**: "all standard" means that each listed main declaration depends on no axiom other than `propext`, `Classical.choice`, `Quot.sound`.

**Pending (not yet approved)** records later work that has not been approved as a change of status.

In the notes, a sentence introduced by "Records:" is taken from the project's internal records and was not checked again when the index was generated. The prose notes were written by hand; the declaration names, files, hypotheses, conclusions and axioms were printed by Lean.

## Papers

| Paper | Entries | DONE | with hypothesis | partial | print false, repaired | not formalized | auxiliary | open |
|---|---|---|---|---|---|---|---|---|
| [M. Laczkovich, Tilings of convex polygons with congruent triangles, Discrete Comput. Geom. 48 (2012)](index/laczkovich-dcg48-2012.md) | 33 | 24 | 0 | 5 | 2 | 2 | 0 | 0 |
| [M. Laczkovich, Combinatorica 10 (1990)](index/laczkovich-combinatorica10-1990.md) | 15 | 15 | 0 | 0 | 0 | 0 | 0 | 0 |
| [M. Laczkovich, Discrete Math. 140 (1995)](index/laczkovich-discretemath140-1995.md) | 18 | 18 | 0 | 0 | 0 | 0 | 0 | 0 |
| [M. Laczkovich, Discrete Comput. Geom. 19 (1998)](index/laczkovich-dcg19-1998.md) | 13 | 10 | 0 | 3 | 0 | 0 | 0 | 0 |
| [M. Beeson, arXiv:1206.1974](index/beeson-1206.1974.md) | 70 | 26 | 15 | 12 | 1 | 0 | 16 | 0 |
| [M. Beeson, arXiv:1206.2229](index/beeson-1206.2229.md) | 94 | 72 | 13 | 4 | 0 | 3 | 2 | 0 |
| [M. Beeson, arXiv:1206.2231 (Part I), 1206.2230 (Part II), 1206.2228 (Part V)](index/beeson-triangle-tiling-1206.2228-2231.md) | 8 | 2 | 1 | 3 | 1 | 1 | 0 | 0 |
| [M. Beeson, arXiv:1811.09723 (version 5)](index/beeson-1811.09723.md) | 2 | 0 | 0 | 1 | 1 | 0 | 0 | 0 |
| [M. Beeson and Rosu, arXiv:2607.23453](index/beeson-rosu-2607.23453.md) | 45 | 38 | 3 | 2 | 0 | 0 | 2 | 0 |
| [M. Beeson and Y. X. Zhang, arXiv:2604.01314 (the entry Theorem 1.2 is Zhang's theorem as quoted there)](index/beeson-zhang-2604.01314.md) | 17 | 10 | 0 | 7 | 0 | 0 | 0 | 0 |
| [M. Beeson, M. Laczkovich and Y. X. Zhang, arXiv:2604.03609 (version 3), Erdos problem 633](index/beeson-laczkovich-zhang-2604.03609.md) | 37 | 33 | 1 | 0 | 0 | 0 | 3 | 0 |
| [Auxiliary library statements (no single paper item)](index/auxiliary-library-statements.md) | 6 | 4 | 2 | 0 | 0 | 0 | 0 | 0 |
| [Statements of this project about polygons with a 2 pi/3 tile (not printed in any paper)](index/project-statements-polygons.md) | 5 | 0 | 0 | 1 | 0 | 0 | 2 | 2 |
| **Total** | 363 | 252 | 35 | 38 | 5 | 6 | 25 | 2 |

## Statement reads, over all entries that are not auxiliary

| Recorded | Entries |
|---|---|
| internal VERIFIED label | 67 |
| internal read of part of the entry | 1 |
| internal read recorded | 198 |
| internal read recorded (it notes possible vacuity) | 3 |
| none recorded | 40 |
| none recorded (the record marks it unaudited) | 29 |

## Coverage of the machine check

* Declarations named in the index whose full name and file were confirmed by Lean, with an axiom print: 766.
* Declarations not loaded in that run, whose axioms were printed separately on 2026-12-10 (all print only `propext`, `Classical.choice`, `Quot.sound`; hypotheses not extracted): 64.
* Declarations with no axiom print: 0.

## Statements that are false as stated, and related notes

The wording "false as stated; corrected form proved" is about the printed sentence. It is not a judgement on the paper's results or its author. See the entries marked PRINT-FALSE-REPAIRED, and the entries TT Part V Lemma 7 (counterexamples on explicit tilings, no corrected form) and, in Laczkovich 2012, Theorem 2.1: there the printed clause (v) is false as stated if the names of alpha and beta are held fixed, while the form allowing them to be interchanged is proved. The paper's own proof of Lemma 6.3, the step that produces (v), interchanges alpha and beta, saying their roles are symmetric, so the corrected form is plausibly what was meant. The Lean proof that the fixed-label reading is false is listed as pending.

## Credit

The theorems indexed here are due to M. Laczkovich; M. Beeson; M. Beeson and Rosu; Y. X. Zhang and M. Beeson with Y. X. Zhang; M. Beeson, M. Laczkovich and Y. X. Zhang; and, where cited by those papers, S. L. Snover, C. Waiveris and J. K. Williams and others named there. Some Lean modules are copies of code by M. Beeson, under the Apache License 2.0; rows whose modules import them are marked.
