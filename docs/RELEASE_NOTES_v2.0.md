# Version 2.0: formalizing triangle tiling in Lean

This release extends version 1.0 (2026-10-22). Everything is checked by the Lean kernel (the headline theorems print
the standard axioms only; no `sorry`). Version 1.0 contained one `native_decide`, in
`Draft/LaczFormalJunctionArith.lean` (not used by any headline theorem); it is replaced by `decide +kernel` in 2.0,
and a comment-stripped scan of every file of the deposit finds none. Nothing has been reviewed outside the project, and nothing here is a claim about
Erdős problem 634.

* **Nine statements of Laczkovich are labelled VERIFIED (internal)**: Combinatorica 10 (1990) Thm 1 (all simple
  polygons) and Thm 2 (convex polygons); Discrete Math. 140 (1995) Thm 4.1, 5.1, 5.3; DCG 48 (2012) Thm 2.2, 2.4, 3.4(ii); DCG 19 (1998) Thm 4
  in true-vertex form. The label means: the printed statement as written is the Lean theorem, checked by statement
  comparison, axioms, definition faithfulness and witnesses. All of these checks were made by project-internal
  readers (AI readers); no human outside the project compared any statement with the print. See `docs/VERIFIED.md`.
* New formalization: Laczkovich 1990 Thm 1 and Thm 2 (convex polygons, with a frame corollary; the witnesses for Thm 2 have trivially true conclusions, and a non-trivial cevian witness was added and is unread by a second reader); DM 140 Thm 4.1/4.2/5.1/5.3/5.4; DCG 48 Thm
  2.2/2.4/3.4(ii) and Remark 2.3 (N = 3, 4); DCG 19 Thm 4 and Lemmas 10/12/13 in printed form.
* Beeson 1206.1974: Lemma 4.x, 7.1 to 7.5 (both branches, real witness at N = 10), 7.10, 10.7, 11.9, 11.17;
  1206.2229 Lemmas 14, 15 and partial 16, 25; Beeson-Zhang 3.1/3.2/3.4 (degree step); corrections to TT-I, II, V;
  1811.09723 Lemmas 12, 13; a maximal-segment layer.
* Census of the Beeson-programme map (222 counted rows): DONE 138, DONE-WITH-HYPOTHESIS 36, PARTIAL 44,
  FORMALIZED (mapping) 1, NOT FORMALIZED 3. The row set was re-derived, so this is not a like-for-like change from 1.0.
  See `docs/COVERAGE_V2_UPDATE.md`.
* `docs/PRINTED_GAPS.md` has new neutral courtesy notes, including statements that fail on explicit tilings
  (N = 44, 63, 77, 99, 126, 143, 189, 240, 264). Not yet sent to the authors.
* The Beeson programme is paused pending feedback from the source authors.
* Build note: the deposit is not rebuilt as a separate repository. Every module was built in the development tree,
  one at a time; the modules new in 2.0 are collected in the aggregates `AllV2` (importing `AllV2a` to `AllV2k`, eleven aggregates);
  `AllV2Axioms.lean` prints the axioms of the nine headline theorems and of the new Theorem 2 theorems. The deposit
  has 2,860 `.lean` files (about 28 MiB of Lean source): 1,811 files of 1.0 are kept (1,387 byte-identical, 421 with
  comment-only changes, 3 with code changes), 1,049 are new, and 23 files of 1.0 that no root imports are dropped.
  It includes 34 `Refl.*` search-certificate modules, as in 1.0 (25 reached from `AllV2`), among them `Refl.DataE120`
  (1.3 MB). Modules of the development tree that no root of the deposit imports are not in it (among them 87 `Beeson*`,
  60 of them `BeesonOther1811*`, and 17 `LaczFormalAxioms*`); in particular the 1811.09723 Theorem 5 and Theorem 6 (Case 1) statements are in the
  development tree and not in this deposit.
* Credit: Laczkovich, Beeson, Beeson-Roșu, Beeson-Zhang, Zhang, Snover-Waiveris-Williams; thanks to Paliy and Herdt.
  AI assistance was used in the proofs, the Lean files, the audits and the text (see README).
