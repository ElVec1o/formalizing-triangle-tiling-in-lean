# How to check an entry yourself

This guide goes with [INDEX.md](INDEX.md) and [index.tsv](index.tsv). It is for a reader who wants to decide how much to
believe one entry.

The Lean kernel checks that a proof proves the Lean statement. It does not check that the Lean statement says what the
paper says. That comparison is yours to make. Every comparison recorded in this repository was made inside the project,
by AI readers, and no person outside the project has checked any of them. "internal read recorded" and
"VERIFIED (internal)" mean exactly that.

## What a Lean check establishes

For a theorem that compiles and whose axiom list is contained in `propext`, `Classical.choice`, `Quot.sound`: the
conclusion follows from the stated hypotheses, relative to the definitions the statement uses, assuming the Lean kernel
and the toolchain are correct.

It does not establish that the definitions mean what their names suggest, that the statement is the paper's statement,
that the hypotheses can be satisfied (a theorem with contradictory hypotheses compiles and says nothing), or that the
whole numbered statement is covered.

## Step 1. Find the row

Find the entry in `docs/index.tsv` (one line per entry and declaration) or on its paper page under `docs/index/`. Note:

* `status_recorded` and `statement_read`: the project's record, not an outside check;
* `role`: `main` (the declaration for the printed statement), `printed form`, `witness`, `auxiliary`, `pending`;
* `lean_name` and `lean_file`: the declaration and the file that contains it;
* `check` and `axioms`: what Lean printed for it;
* `witness_note` and `assumption_note`: the recorded limits.

If `check` begins with "in the optional asset, not in this repository", the file is not in this repository; it belongs to
the separately archived optional part (see `README.md`). Version 3.0 of this repository contains the modules that
moved there.

Make sure your copy of the paper is the version whose numbering the paper page uses.

## Step 2. Build only what you need

The toolchain is the one in `lean/lean-toolchain`, with the Mathlib revision in `lean/lake-manifest.json`. Fetch the
prebuilt Mathlib files first (`lake exe cache get` in `lean/`).

A plain `lake build` starts several Lean processes at once, and single modules of this library need several gigabytes.
Build one part at a time, as `README.md` says, or only the module that the row names, with few parallel jobs:

```text
cd lean
lake exe cache get
lake build -j 2 Erdos634.Draft.Laczkovich9Thm24Oct
```

The module name is the path of `lean_file` below `lean/`, with `/` replaced by `.` and without `.lean`. The part that
contains a module is the file `lean/release/parts/<part>.txt` that lists it.

## Step 3. Print the statement and its axioms

Make a scratch file in `lean/`, for example `Check.lean`, that imports the module and prints the declaration:

```lean
import Erdos634.Draft.Laczkovich9Thm24Oct

#check @Erdos634.Laczkovich9.thm24_2012_csym
#print Erdos634.Laczkovich9.thm24_2012_csym
#print axioms Erdos634.Laczkovich9.thm24_2012_csym
#print axioms Erdos634.Laczkovich9.thm24_witness_oct
```

and run `lake env lean Check.lean`. Read every binder of the statement. Then read every definition it mentions, and the
definitions those use (`#print name`, or open the source file). Basic notions:

| Notion | File |
|---|---|
| triangle `Tri`, dissections (tiles cover the target, interiors disjoint) | `lean/Erdos634/Dissection.lean` |
| `Tri.Congruent` (a plane isometry matching vertices up to relabelling, so reflections are allowed), `CongruentDissection` | `lean/Erdos634/Congruence.lean` |
| convex polygons `ConvPoly`, their tilings `PolyTiling`, regular tilings `RegularPQ` | `lean/Erdos634/Draft/LaczFormalThm21Def.lean` |

`#print axioms` must list only `propext`, `Classical.choice`, `Quot.sound` (or fewer). `sorryAx` means something is
unproved; `Lean.ofReduceBool` or `Lean.trustCompiler` means a step was accepted from compiled code; any other name is an
added axiom. Run it on your own build: a list printed in a document, this one included, is only a report.

## Step 4. Compare with the printed statement

Questions that have mattered in this project:

* Is every quantifier there, in the same order?
* Does Lean assume something the paper does not (an irrationality condition, a normalisation of the angle names, a
  non-degeneracy condition, a fact the paper derives)?
* Is the conclusion weaker (one direction only; unordered angles; "for some labelling")?
* Are the angles named by position in the tile (`angleAt 0, 1, 2`) the ones you think?
* For an entry with several declarations: do they together give the printed statement, or only parts of it?
* For "false as stated": check the counterexample against the printed hypotheses, including conventions fixed earlier
  in the paper.

## Step 5. Check that the hypotheses can be met

The `witness` rows name declarations that the records give for this. A name containing "witness" proves nothing by
itself: read its type. A full witness provides objects together with all hypotheses of the theorem. Some listed
witnesses state less (only an arithmetic part, only some hypotheses, or only a conclusion for particular numbers); the
`witness_note` column says so where it is known, but no caution does not mean a witness is adequate.

The decisive test is to let Lean combine the two: take the objects and hypotheses from the witness and apply the
theorem, in an `example` whose type you write out. Then run `#print axioms` on the witness too. If the column says
"none recorded", "No full witness recorded" or "Possibly vacuous", treat satisfiability as not shown.

## What the index records about its own checks

* `check` = "name and file confirmed by Lean; axioms printed": Lean loaded the module, found the name in that file,
  printed its binders, conclusion and axioms (development tree, already compiled files; not a clean rebuild).
* `check` = "axioms printed by Lean (2026-12-10); ... hypotheses not extracted": the axioms were printed in a separate
  run; the hypotheses and conclusion are not in the index; read them in Lean.
* The comparison with the papers was not repeated when the index was generated.

## Credit

The mathematics is due to the authors of the papers: M. Laczkovich; M. Beeson; M. Beeson and G. Roșu; M. Beeson and
Y. X. Zhang; Y. X. Zhang; M. Beeson, M. Laczkovich and Y. X. Zhang; and the authors they cite. Some Lean files are copies
of M. Beeson's code under the Apache License 2.0 (see `THIRD_PARTY.md`).
