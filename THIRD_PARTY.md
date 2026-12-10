# Third-party code in this repository

This repository contains Lean code written by Michael Beeson, copied from his public repository TriangleTilingPrimeLean. The code is his
and is licensed under the Apache License, Version 2.0, not under this repository's MIT licence. It is included with his
permission. Each copied file carries a header naming the source repository, the commit and the licence, and saying what was
changed. The mathematics formalized in these files is M. Beeson's and G. Roșu's.

## 1. TriangleTilingPrimeLean

| | |
|---|---|
| Source | https://github.com/mjbeeson/TriangleTilingPrimeLean |
| Commit | `7880520e81b39e48af61ebf59548ccccfe2d8371` (2026-11-09) |
| Subject | M. Beeson and G. Roșu, "Tiling a triangle into a prime number of congruent triangles", arXiv:2607.23453 |
| Licence | Apache License 2.0; copy: `lean/Erdos634/Draft/Wk84BP_LICENSE-Apache-2.0.txt` |
| Files | 102 Lean files, `lean/Erdos634/Draft/Wk84BP_*.lean` (`Wk84BP_<Folder>_<Module>.lean`), one per upstream file `TriangleTiling/<Folder>/<Module>.lean`: folders Gamma120, Isosceles, Prime, RightTile, ThreeAlpha, Tiling, TwoCs |
| Changes | header added; import lines renamed to the copied module names. Namespaces, statements and proofs unchanged. |

M. Beeson's IsoscelesTilingsLean (commit `4e2c7dabd9eba9b509354fb672565ab111038c29`), copied into the development
tree of this project, is not in this release: no release module imports it.

## 2. Our files that use this code

These files are ours (MIT) and import the copied modules directly. Each says so in its header and credits M. Beeson:
`Wk84B1` and `Wk84L34` (under `lean/Erdos634/Draft/`); the part root `Erdos634.Release.ThirdPartyBeeson` imports the copied
modules as well. In the index, entries whose
declarations import the copied code are marked "uses M. Beeson's code" (marked by import closure, not by actual use of a
constant).

## 3. Licence compliance (Apache License 2.0, section 4)

* (a) A copy of the licence is shipped next to each group of copied files.
* (b) Every copied file states in its header that it was changed and how.
* (c) The upstream files carry no per-file copyright notice and the upstream LICENSE has the unfilled appendix line; the
  attribution in the upstream README (mathematics by M. Beeson and G. Roșu) is reproduced above
  and in `NOTICE`.
* (d) The upstream repository has no NOTICE file at this commit; our `NOTICE` lists the third-party code anyway.

The upstream README also says that its Lean code was written with an AI system under M. Beeson's direction; that is
his statement about his code.
