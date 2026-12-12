# Formalizing triangle tiling in Lean

Author: Vico Bonfioli. Version 4.0.2 (2026-12-12). Versions 4.0.1 and 4.0.2 differ from 4.0 only in the citation metadata and documentation (`CITATION.cff`, `README.md`, `SHA256SUMS`, `docs/RELEASE_NOTES_v4.0.1.md`, `docs/RELEASE_NOTES_v4.0.2.md`); every Lean file is byte-identical to version 4.0.

Archived on Zenodo: this version: the DOI is added to this file after archiving (see the Zenodo record of version 4.0.2); version 4.0.1 doi:10.5281/zenodo.25121062 (version 4.0 was not archived on Zenodo, because its `CITATION.cff` listed three licences and Zenodo accepts one); optional part (see below) doi:10.5281/zenodo.25121714; all versions (concept DOI) doi:10.5281/zenodo.23624586; previous
version 3.0 doi:10.5281/zenodo.23671483.

A Lean 4 / Mathlib formalization of published results on tilings of polygons and triangles by congruent and by similar
triangles, from the work of M. Laczkovich, M. Beeson, Beeson and Roșu, Beeson and Zhang, Zhang, and Beeson, Laczkovich
and Zhang. It grew out of work on Erdős problem 634 (for which N can a triangle be cut into N congruent triangles). **This
repository does not claim a solution of that problem**, and it contains no module that decides whether a particular N is a
tile count.

Version 4.0 splits the library into parts that build separately (one per paper or group of papers), adds an index from
each paper statement to its Lean declarations, and adds the work done since 3.0. What changed is in
`docs/RELEASE_NOTES_v4.0.md`.

## Read this first

* **Kernel-checked, not externally reviewed.** Every theorem here is checked by the Lean kernel. Every declaration named in
  the index has an axiom print, and each depends on no axiom other than `propext`, `Classical.choice` and `Quot.sound`
  (830 declarations: 766 printed with their statements, 64 more printed separately on 2026-12-10; no entry is without an
  axiom print). Banned-token scan of the
  release set, comments stripped (`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, ...):
  no occurrence in the code (comments removed) of the 4,645 Lean files: 0 each for `sorry`, `admit`, `axiom` declarations, `native_decide`, `ofReduceBool`, `#eval`, `unsafe`, `implemented_by`, `@[extern]`.
  **Nobody outside the project has checked any of it.**
* **A Lean theorem proves what its statement says.** Whether that statement is the printed theorem is a separate
  question. The index says, for each entry, whether a comparison of the Lean statement with the paper is recorded.
  All such comparisons were made inside the project, by AI readers. "VERIFIED (internal)" is the project's label for
  such a comparison; it is not an outside verification.
* **The status column is the project's own record.** "DONE" means the statement is recorded as formalized. It does not
  by itself mean that the Lean statement was compared with the paper: see the column "Statement read".
  252 entries are DONE; of these, 248 have a recorded statement read and 4 have none.
* **Witnesses.** A theorem with unsatisfiable hypotheses says nothing. Where the records name a declaration showing that
  the hypotheses can be met, the index gives it; "none recorded" does not mean that the hypotheses are satisfiable.
* **Printed statements found false as stated.** A few printed sentences are false as written, and a corrected form is
  proved. The index states these neutrally; they are about the printed sentence, not about the papers' results.

## Contents

| Path | What |
|---|---|
| `lean/` | the Lean library, split into parts: Core (2,360 modules), Laczkovich (1,660), BeesonRosuZhang (239), Beeson (237), ThirdPartyBeeson (102) and Erdos633 (34), 4,632 modules in all |
| `lean/Erdos634/Draft/Wk84BP_*.lean` (and `lean/Erdos634/Draft/Wk84BP_LICENSE-Apache-2.0.txt`) | Lean code by M. Beeson, Apache-2.0 (see `THIRD_PARTY.md`) |
| `docs/INDEX.md`, `docs/index/*.md` | the index: one page per paper, each statement with its Lean declarations, status, statement read, witness and axioms |
| `docs/index.tsv` | the same, machine-readable (one line per entry and declaration) |
| `docs/CHECKING.md` | how to check an entry yourself: find the declaration, print its statement and axioms, test its hypotheses |
| `docs/UNAVAILABLE.md` | every entry not marked DONE (not formalized, partial, with a hypothesis, printed form false, auxiliary, open), with the reason; generated from `docs/index.tsv` |
| `docs/PRINTED_GAPS.md` | points where a printed argument needed repair, stated neutrally (from earlier versions, updated) |
| `docs/RELEASE_NOTES_v4.0.md` | what changed since 3.0 |
| `NOTICE`, `THIRD_PARTY.md`, `LICENSE` | licences and third-party code |

## Papers covered

| Paper | Entries | Index page |
|---|---|---|
| M. Laczkovich, Combinatorica 10 (1990) | 15 | `docs/index/laczkovich-combinatorica10-1990.md` |
| M. Laczkovich, Discrete Math. 140 (1995) | 18 | `docs/index/laczkovich-discretemath140-1995.md` |
| M. Laczkovich, Discrete Comput. Geom. 19 (1998) | 13 | `docs/index/laczkovich-dcg19-1998.md` |
| M. Laczkovich, Discrete Comput. Geom. 48 (2012) | 33 | `docs/index/laczkovich-dcg48-2012.md` |
| M. Beeson, arXiv:1206.1974 | 70 | `docs/index/beeson-1206.1974.md` |
| M. Beeson, arXiv:1206.2229 | 94 | `docs/index/beeson-1206.2229.md` |
| M. Beeson, arXiv:1206.2228, 1206.2230, 1206.2231 | 8 | `docs/index/beeson-triangle-tiling-1206.2228-2231.md` |
| M. Beeson, arXiv:1811.09723 | 2 | `docs/index/beeson-1811.09723.md` |
| M. Beeson and G. Roșu, arXiv:2607.23453 | 45 | `docs/index/beeson-rosu-2607.23453.md` |
| M. Beeson and Y. X. Zhang, arXiv:2604.01314 (with Zhang's theorem as quoted there) | 17 | `docs/index/beeson-zhang-2604.01314.md` |
| M. Beeson, M. Laczkovich and Y. X. Zhang, arXiv:2604.03609 (Erdős problem 633) | 37 | `docs/index/beeson-laczkovich-zhang-2604.03609.md` |
| Auxiliary library statements (no single paper item) | 6 | `docs/index/auxiliary-library-statements.md` |
| Statements of this project about polygons with a 2π/3 tile (not printed in any paper) | 5 | `docs/index/project-statements-polygons.md` |
| **Total** | 363 | `docs/INDEX.md` |

## How to build

Toolchain: `leanprover/lean4:v4.30.0`, Mathlib `v4.30.0` (commit `c5ea00351c28e24afc9f0f84379aa41082b1188f`) (`lean/lean-toolchain`, `lean/lake-manifest.json`).
Each part has its own root module (`Erdos634.Release.Core`, `Erdos634.Release.Laczkovich`, `Erdos634.Release.BeesonRosuZhang`, `Erdos634.Release.Beeson`, `Erdos634.Release.ThirdPartyBeeson`, `Erdos634.Release.Erdos633`, in `lean/Erdos634/Release/`; the module list of each part, dependencies first, is in `lean/release/parts/`, and `lean/Erdos634.lean` imports all six roots). Build one part at a time. A parallel build of a large part can use
more memory than an ordinary machine has; `lake build -j 2 <Part>` is a safer start. The two largest witness modules of 3.0, `G3CIso2673` and `G3CF1n3240` (recorded peak memory up to 14.7 GB in one Lean process), the modules that import them, and the modules that need search certificates beyond those of 3.0 are not in this repository; they form a separate optional part, archived on its own with a SHA-256 manifest at doi:10.5281/zenodo.25121714 (1,283 modules, an overlay of this repository; kernel-checked locally in the project, not built in continuous integration). Twelve modules of 3.0 moved there: `ADMControl`, `BeesonMap20a`, `BeesonMap20c`, `BeesonMap23a` (the declarations of rows R-T19 to R-T22), `BeesonMapAxiomsB`, `G3CF1n3240`, `G3CF1nControl`, `G3CIso2673`, `G3CIsoControl`, `OtherSpectraFull`, `RSBWitness`, `RSGWire`; version 3.0 keeps them. 18 index entries name a declaration (main, witness or auxiliary) whose file is in the optional part and not in this repository: I-L12.2, I-L12.3, I-L12.4, I-L12.8, I-T12.10, I-T12.11, I-T12.12, R-T19 to R-T22, T-L39 to T-L43 and T-T25, and Z-T5.2.
The release set was built from a clean clone: yes, from a clean checkout on GitHub-hosted Linux runners (4 CPU, 16 GB RAM), module by module in the six parts (GitHub Actions run 48667974384, 10 to 11 December 2026): all modules built, no errors. The axiom check of each part then ran against those builds (run 48897010510): every declaration printed (Core 324, Laczkovich 100, BeesonRosuZhang 38, Beeson 165, Erdos633 21; ThirdPartyBeeson has no headline declaration) depends only on propext, Classical.choice and Quot.sound. The first check script of run 48667974384 mis-read declaration names ending in a prime and wrapped axiom lists; `ci/scripts/axioms_gate.sh` was corrected and re-run on the same builds, and the corrected script is the one in this release.

## Credit

The mathematics is that of the papers' authors: M. Laczkovich (Combinatorica 10 (1990); Discrete Math. 140 (1995);
Discrete Comput. Geom. 19 (1998) and 48 (2012)); M. Beeson (arXiv:1206.1974, 1206.2228, 1206.2229, 1206.2230,
1206.2231, 1811.09723); M. Beeson and G. Roșu (arXiv:2607.23453); M. Beeson and Y. X. Zhang (arXiv:2604.01314);
Y. X. Zhang (arXiv:2512.22696); M. Beeson, M. Laczkovich and Y. X. Zhang (arXiv:2604.03609); and, where those papers use
them, S. L. Snover, C. Waiveris and J. K. Williams (Discrete Math. 91 (1991)) and the other authors they cite.
Thanks also to Herdt for equilateral tilings used as controls and examples (among them the 1215-tiling).
Some Lean files are copies of M. Beeson's code, used with his permission under the Apache License 2.0 (see
`THIRD_PARTY.md`).

How this was produced: an AI system (Claude, Anthropic) assisted in writing the Lean files, the internal reads and the
text; the questions and research directions came from Vico Bonfioli, who is responsible for the contents.

## Licence

Text and documentation: CC BY 4.0. Lean code: MIT, except the third-party files by M. Beeson, which are Apache-2.0.
See `LICENSE`, `NOTICE` and `THIRD_PARTY.md`.
