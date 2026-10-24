# Coverage update for version 2.0

Everything here is NOTE/UNAUDITED except the nine rows of `VERIFIED.md`, and none of it has been reviewed outside
the project. The row tables of version 1.0 (`COVERAGE_*.md`) are kept; this document gives the new census, the
open-items summary and what moved. Formalization work about third-party theorems; no claim about Erdős problem 634.

Sources of the numbers: the census is a count over the project's Beeson-programme map, last version of
2026-10-24 (the file version v41; its status column is identical to v40), counted by a script. The open-items
numbers are from the project's register of open items, third recount, state 2026-10-25 about 01:00. Nothing was
re-counted after that time.

## 1. Census of the Beeson-programme map

Statuses: DONE (statement proved in Lean as printed or as repaired and recorded), DWH (done with a named
hypothesis, or the print is false as written and the repaired statement is proved), PARTIAL, FORMALIZED (mapping)
(the object is formalized but the printed theorem is not claimed), NF (not formalized). 242 rows, of which 20 are
sub-rows not counted; **222 counted rows**.

| status | rows |
|---|---|
| DONE | 138 (of which 15 depend on `lacz51_all`, a result with an internal audit "SOUND WITH GAPS") |
| DONE-WITH-HYPOTHESIS | 36 |
| PARTIAL | 44 |
| FORMALIZED (mapping) | 1 |
| NOT FORMALIZED | 3 |
| counted | 222 |
| sub-rows, not counted | 20 |

**Comparison with 1.0, with a warning.** Version 1.0 reported 204 rows (51 DONE, 15 DONE depending on
`lacz51_all`, that is 66 DONE in all, 31 DONE-WITH-HYPOTHESIS, 54 PARTIAL, 46 NOT FORMALIZED, 7 OUT OF SCOPE). The row set has since
been re-derived and enlarged (new sub-rows, rows for other papers, rows for the out-of-scope items), so the
numbers are not a like-for-like difference. The honest summary is: the rows previously marked NOT FORMALIZED
are now 3 in the new row set, with most of the movement coming from statements that now exist in Lean, in part
as repaired statements recorded as DWH or PARTIAL.

By paper (counted rows, same map; the grouping is by row-ID prefix):

| group | DONE | DWH | PARTIAL | mapping | NF | rows |
|---|---|---|---|---|---|---|
| Beeson 1206.2229 (tilings of triangles) | 74 | 13 | 5 | 0 | 1 | 93 |
| Beeson 1206.1974 (isosceles targets) | 19 | 16 | 17 | 1 | 1 | 54 |
| Beeson–Roșu | 32 | 2 | 9 | 0 | 0 | 43 |
| Beeson–Zhang and Zhang | 8 | 1 | 8 | 0 | 0 | 17 |
| other Beeson papers (1206.2228, 1206.2230, 1206.2231, 1811.09723) | 1 | 2 | 4 | 0 | 1 | 8 |
| 1811.09723 rows | 0 | 1 | 1 | 0 | 0 | 2 |
| shared layers (fan, bridge, vertex fan, definitions) | 4 | 1 | 0 | 0 | 0 | 5 |
| total | 138 | 36 | 44 | 1 | 3 | 222 |

## 2. Laczkovich side

* Statements labelled VERIFIED (internal): 9 (`VERIFIED.md`): Combinatorica 1990 Thm 1 and Thm 2; DM 140 Thm 4.1, 5.1, 5.3;
  DCG 48 Thm 2.2, 2.4, 3.4(ii); DCG 19 Thm 4 (true-vertex form).
* All other Laczkovich statements remain NOTE/UNAUDITED. Two rows have been held back from the label for a reason
  about reading, not about the proof: DCG 48 Theorem 2.1 and Lemma 3.8.

## 3. What moved since 1.0, by paper

**Laczkovich, Combinatorica 10 (1990).** Theorem 1 for all simple polygons with only a proper-corner hypothesis
(earlier: triangle, convex polygon, non-convex polygon under a hypothesis, then the unconditional simple-polygon
form); Lemma 3; Theorem 2 for rectangles (coordinates in the cotangent field once the width is); Theorem 2 in full
for convex polygons (`laczkovich1990_thm2_verbatim`, file `LaczComb2VH`, with the frame corollary
`laczkovich1990_thm2_frame`, file `LaczComb2VWC`; labelled VERIFIED (internal), see `VERIFIED.md` row 9, whose
witnesses have trivially true conclusions, with a non-trivial cevian witness added and not yet read by a second
reader); Theorem 23 for congruent and similar tiles with witnesses. Theorem 2 does not follow from Theorem 1 by a
short step; it is proved by the modules `LaczComb2VA` to `LaczComb2VI`.

**Laczkovich, Discrete Math. 140 (1995).** Theorems 4.1 (similar tiles), 4.2 (`s(T) <= 6` and finiteness), 5.1 (printed
form), 5.3 (verbatim form with finiteness), 5.4; Lemma 5.2.

**Laczkovich, DCG 48 (2012).** Theorems 2.2, 2.4, 3.4(ii); Remark 2.3 for N = 3 (a continuum of non-similar
triangles with irregular two-tile tilings) and N = 4 (kite family); N >= 5 remains open; Theorem 2.1 literal
corollary and a branch table. Theorem 3.4 (i) and (iii) are not covered.

**Laczkovich, DCG 19 (1998).** Theorem 4 for the region of any simple polygon with explicit constant, in true-vertex
form; Lemmas 10, 12, 13 for the printed system (the print's proof of Lemma 9 minimizes under a corner-sum condition
that the printed system captures; bounds differ from the print by a term n; the hypotheses of Lemmas 12 and 13 have
no witness, and it is not proved that none exists).

**Beeson, arXiv 1206.1974 (isosceles targets).** Lemmas 4.1 to 4.5 (wrappers; Lemma 4.4 repaired, since the printed
classification omits (6,8,10)); Lemma 4.3 second part (printed list incomplete); Lemma 7.1 for a real dissection;
Lemma 7.2 (in-degree, no boundary start); Corollary 7.3, irrational branch, with a real witness at N = 10; Lemma 7.4
and 7.5 (both the irrational branch, with the real N = 10 witness, and the printed part (ii)); Theorem 7.6 with
corrected angle clauses; Theorem 7.8 and Corollary 7.9; Theorem 7.10 constructions (i) to (iv), where the printed
"iff" in (ii) fails at N = 50; Theorem 10.7 in a labelling-free form; Lemma 11.9 by a new argument; Lemma 11.11
counting and Theorem 11.18 repaired arithmetic (N from 16 to 44 except 20, 28, 36, 44); Lemma 11.17; Lemma 12.2 at
fan level. The maximal-segment layer (existence through any tile edge, uniqueness, endpoints are tile vertices,
essential segment relation) is new.

**Beeson, arXiv 1206.2229.** Lemmas 14 and 15 on a real dissection (Lemma 15 degrees and boundary start); Lemma 16
patterns (hatchet and mace cores) with one hypothesis open; Lemma 25 per maximal segment, with the per-tile
value as hypothesis; Lemma 37 and Lemma 46 as in 1.0.

**Beeson–Zhang.** Lemmas 3.1, 3.2 (fan parity), 3.4 (degree step, indegree, no boundary start), 3.5 with a
hypothesis; TT-I, TT-II, TT-V corrections and refuting tilings (see `PRINTED_GAPS.md`).

**Beeson 1811.09723.** Lemmas 12 and 13 as corrected counting statements with witnesses; Lemma 14 arithmetic half;
Theorem 5 (`N >= 12`) under the aligned hypotheses `Thm5Full`, which are narrower than the print (internal audit:
SOUND WITH GAPS, the gaps lying in our statement), and Theorem 6, Case 1: both are in the development tree, **not in
this deposit** (the modules `BeesonOther1811F` to `BeesonOther1811H24` were excluded because their import closure
reaches search certificates); they are listed here as work done, not as part of the files you can build.

**Erdős 633 paper (Beeson–Zhang 2604.03609).** Theorems 5, 6, 8 discharged from Lean; Theorem 1 forward direction
for congruent tilings, conditional on Beeson 1206.2229 Theorem 4 as a hypothesis.

**Zhang (2512.22696).** Unchanged from 1.0.

## 4. Open items

The project keeps a register of open items: 114 rows, about 280 items, as of 2026-10-25 about 01:00. In summary:

| class | rows | note |
|---|---|---|
| tasks with no recorded reason they cannot be done | 79 (196 items) | 22 closed, 13 partial, 44 open |
| tasks whose stated reason for not doing them is not yet checked | 17 (24 items) | 1 closed, 3 partial, 13 open |
| blocked by a print that is false as written (so a repaired statement is the target) | 16 rows, 31 items | |
| blocked by open mathematics | 9 rows, 28 items | |
| external check needed | 1 row | Erdős 633 Props 19 to 22 (rank-zero elliptic curves) |
| no real tiling known to witness the hypotheses | 1 row | a Beeson 1206.1974 row on isosceles targets with angles (alpha, beta, 2 alpha) |
| decision of the project owner needed | 3 rows | |

These classes are the project's own bookkeeping. The class totals add to 126 rows against 114 unique register rows,
because the print-defect class lists items that duplicate facts recorded inside rows of other classes.

The statements most clearly unfinished: DCG 48 Theorem 3.1 only-if and Theorem
3.4 (i), (iii), Lemma 3.5 and Theorem 3.6 (partial); Beeson 1206.1974 Lemma 7.2 in the form with a general pivot
hypothesis (only the printed-clause variant is proved); Theorem 11.18 for N = 20, 28, 36, 44 and N >= 45; Lemma 12.2
beyond fan level; Beeson–Zhang Lemma 3.4 as a statement about real tilings (no real tiling is known to satisfy its
three hypotheses together, since the no-relation hypothesis fails on the 143-tiling).
