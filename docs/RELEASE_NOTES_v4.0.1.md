# Release notes, version 4.0.1 (2026-12-12)

Previous version: 4.0 (2026-12-12, GitHub release only).

Version 4.0.1 differs from 4.0 only in the citation metadata. Every Lean file, every CI file and every other file of
version 4.0 is byte-identical (checked with `git diff v4.0 v4.0.1 --stat`: `CITATION.cff`, `README.md`,
`SHA256SUMS` and this file).

* Why: Zenodo rejected the `CITATION.cff` of version 4.0 (`Invalid CITATION.cff: {'license': ['Not a valid string.']}`),
  because it listed three licences (MIT, CC-BY-4.0, Apache-2.0) and Zenodo accepts one. Version 4.0 therefore has no
  Zenodo record.
* `CITATION.cff`: `license` is now `CC-BY-4.0`, the licence of the archived record, and `version` is `4.0.1`. The licences
  of the code and of the third-party files are unchanged and stated in `LICENSE`, `NOTICE` and `THIRD_PARTY.md`
  (the Lean code by M. Beeson stays under the Apache License 2.0).
* `README.md`: the version line and the archive line.
* `SHA256SUMS`: regenerated; the entries of all other files are unchanged.

All statements of the release notes of version 4.0 (build, axiom check, statement reads, the optional part) hold
unchanged for 4.0.1: the checks of GitHub Actions runs 48667974384 and 48897010510 were made on the identical Lean tree.
Internal checks only; nobody outside the project has checked it.
