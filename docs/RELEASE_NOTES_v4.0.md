# Release notes, version 4.0 ({{RELEASE_DATE}})

Previous version: 3.0 (2026-10-26, doi:10.5281/zenodo.23671483). Everything below is kernel-checked and internally read
only; nobody outside the project has checked it. Counts in braces are filled in from the final record.

## 1. Layout

* The library is split into parts that build separately: Core (2,360 modules), Laczkovich (1,659), BeesonRosuZhang (239), Beeson (236), ThirdPartyBeeson (102) and Erdos633 (34), 4,630 modules in all. Each part has a root module and its own import
  closure; no part imports a module outside the release set ({{CLOSURE_CHECK_RESULT}}).
* M. Beeson's Lean code that the library uses is shipped in its own files (`lean/Erdos634/Draft/Wk84BP_*.lean`), marked as his, under the Apache
  License 2.0, with `NOTICE` and `THIRD_PARTY.md` (see section 5).
* The two largest witness modules of 3.0, `G3CIso2673` and `G3CF1n3240` (recorded peak memory up to 14.7 GB in one Lean process), the modules that import them, and the modules that need search certificates beyond those of 3.0 are not in this repository; they form a separate optional part, to be archived on its own with a SHA-256 manifest. Twelve modules of 3.0 moved there: `ADMControl`, `BeesonMap20a`, `BeesonMap20c`, `BeesonMap23a` (the declarations of rows R-T19 to R-T22), `BeesonMapAxiomsB`, `G3CF1n3240`, `G3CF1nControl`, `G3CIso2673`, `G3CIsoControl`, `OtherSpectraFull`, `RSBWitness`, `RSGWire`; version 3.0 keeps them. 18 index entries name a declaration (main, witness or auxiliary) whose file is in the optional part and not in this repository: I-L12.2, I-L12.3, I-L12.4, I-L12.8, I-T12.10, I-T12.11, I-T12.12, R-T19 to R-T22, T-L39 to T-L43 and T-T25, and Z-T5.2.
* Search certificates are not added: the release keeps the 34 modules of 3.0 under `lean/Erdos634/Refl/` (certificate data and checkers) and no others.
* Comments in the Lean files were edited to remove references to the project's internal working files. Only comments
  changed: for every file, the code with comments removed is byte-identical before and after (checked by a SHA-256 of
  the comment-stripped text and by a separate check that every edit lies inside a comment).

## 2. The index

New: `docs/INDEX.md`, one page per paper, and `docs/index.tsv`. For each paper statement it gives the Lean
declarations, the file, the recorded status, whether a statement read is recorded, the witness named by the records, and
the axioms. `docs/CHECKING.md` explains how to check an entry. 363 entries; 766 declarations
were confirmed by Lean (full name, module, statement, axioms).

The status column is the project's record. "DONE" does not mean that a statement read was made; the separate column says
whether one is recorded. In this version: 252 DONE, 35 with an extra hypothesis, 38 partial,
5 printed form false and corrected form proved, 6 not formalized, 25 auxiliary, 2 open.
Statement reads recorded: 67 with the internal label VERIFIED, 202 other internal reads,
69 none recorded.

## 3. New formalizations since 3.0

By paper (1,498 modules new since 3.0, plus the 12 part-root files and a new top module `lean/Erdos634.lean`; the list is
`git diff --name-status v3.0 v4.0 -- lean/`):

* **Laczkovich, Discrete Comput. Geom. 19 (1998), Theorem 2** (s(R_n) is infinite for the regular n-gon R_n).
  For 3 <= n <= 18 the regular n-gon is a union of finitely many similar symmetric trapezoids with disjoint interiors
  (`Wk104J.thm2_upto18`; n <= 12 had earlier proofs), hence, with Proposition 1 (`Wk79`, `thm2_s_of`), the printed
  conclusion holds for 3 <= n <= 18. For 7 <= n <= 18 there are decompositions with 21, 24, 36, 50, 66, 84, 117, 154,
  195, 272, 391 and 684 pieces (`Wk104L.exact_7` to `exact_18`; existence, not minimality; 21 and 24 are the paper's
  counts for n = 7 and 8). **For n >= 19 the theorem is not reproduced.** The paper omits that construction. The
  continuation of the n = 7 chain cannot close for n >= 19 (`Wk104H.no_chain`); this says nothing about other
  decompositions. The geometry is Laczkovich's.
* **Laczkovich, Discrete Comput. Geom. 48 (2012), Theorem 2.1, clause (v).** Read with the names of alpha and beta held
  fixed, the printed clause (v) is false as stated; a Lean counterexample is `Wk107.not_thm21PrintedFixedLabels` (an
  octagon with gamma = pi/4). The form that allows alpha and beta to be interchanged holds
  (`theorem21_unconditional_printed_v`). The paper's proof of Lemma 6.3, the step that gives (v), interchanges alpha and
  beta, saying their roles are symmetric, so the corrected form is plausibly what was meant.
* **Laczkovich 2012, Lemmas 4.2 and 4.5; DCG 19, Lemmas 12 and 13.** Partial witnesses (every hypothesis but one); the
  statements stay PARTIAL (`Wk105`, `Wk105B`, `Wk105C`).
* **Laczkovich 2012, Lemmas 8.1 and 9.1 (graph clauses).** For Lemma 9.1, under the printed hypotheses (gamma = pi/2) the
  graph of the clause has no edges (`Wk106.lemma91_Ga_empty`, no hypothesis added); so the clause is satisfied only by the
  empty graph. Lemma 8.1: a reduction only (`Wk106.lemma81_edge_on_cycle`). Both are listed as limited.
* In all, 51 index entries have every listed main declaration in a module new since 3.0 (Laczkovich 2012: 17; Laczkovich 1990: 11;
  Discrete Comput. Geom. 19: 8; Laczkovich 1995: 5; Beeson 1206.1974: 3; Beeson and Zhang: 3; Beeson 1206.2229: 2;
  Beeson and Roșu: 2), counted from `docs/index.tsv` against the file list of 3.0; this includes the items above.

## 4. Record changes

* 9 entries were lowered after the internal reads recorded on 2026-12-10: T-C3, T-C9, Z-L3.5(1), I-T2.1, I-L10.1,
  I-L11.6, R-L11, R-L17, R-L27. Those reads raised no status. Changes between 3.0 and the record of 2026-12-01 are not
  listed here.
* Entries whose listed declaration was a different or weaker one now name the later declaration, with a note.
* Entries whose witness is weak (for example, a witness whose type is not about a tiling) carry a caution.

## 5. Third-party code

* `lean/Erdos634/Draft/Wk84BP_*.lean`: 102 files from M. Beeson's TriangleTilingPrimeLean (commit 7880520e), a formalization of
  Beeson and Roșu, arXiv:2607.23453. Apache-2.0.
* Changes: a header and the import lines only; the licence is in `lean/Erdos634/Draft/Wk84BP_LICENSE-Apache-2.0.txt`.
  Used with the author's permission.
* M. Beeson's IsoscelesTilingsLean (the N = 45 development of arXiv:1206.1974) is not in this release: no release
  module imports it.

## 6. Not in this release

* Modules about which N are tile counts, and any search certificate beyond those of 3.0.
* Statements listed in `docs/UNAVAILABLE.md` (46): not formalized, partly formalized, or open.
* Discrete Comput. Geom. 19, Theorem 2 for n >= 19 (see section 3).

## 7. Known limits

* No outside reader has compared any Lean statement with the paper.
* 4 DONE entries have no recorded statement read.
* 27 entries have no axiom print, among them Theorems 6 and 25 of arXiv:1206.2229, Theorems 19, 20, 21 and 22 of arXiv:2607.23453, and one of the three declarations for Theorem 5.2 of arXiv:2604.01314.
* The build from a clean clone: {{CLONE_BUILD_RESULT}}.
