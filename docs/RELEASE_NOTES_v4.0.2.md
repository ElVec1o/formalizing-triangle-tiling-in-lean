# Release notes, version 4.0.2 (2026-12-12)

Previous version: 4.0.1 (2026-12-12, doi:10.5281/zenodo.25121062).

Version 4.0.2 differs from 4.0.1 only in documentation and metadata. Every Lean file and every CI file is byte-identical
(`git diff v4.0.1 v4.0.2 --stat`: `CITATION.cff`, `README.md`, `SHA256SUMS` and this file).

* The optional part announced in the release notes of version 4.0 ("to be archived on its own") is now archived:
  doi:10.5281/zenodo.25121714 (record https://zenodo.org/records/25121714), 1,283 Lean modules, about 545 MB of sources,
  with a SHA-256 manifest and a per-module manifest. It is an overlay of this repository and is not standalone. Its
  modules were kernel-checked locally in the project and were not built in continuous integration; nobody outside the
  project has checked them.
* `README.md` links that DOI, and the version and archive lines are updated. `CITATION.cff`: `version` is 4.0.2.
* `SHA256SUMS`: regenerated; the entries of all other files are unchanged.

The statements of the release notes of versions 4.0 and 4.0.1 (build, axiom check, statement reads) hold unchanged, since the Lean tree is identical.
