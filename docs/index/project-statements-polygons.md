# Statements of this project about polygons with a 2 pi/3 tile (not printed in any paper)

These are not theorems of a paper. They specialise Laczkovich's classification.

[Back to the index](../INDEX.md). How to check a row: [CHECKING.md](../CHECKING.md). All reads are internal; no outside check.

| Item | Status | Statement read | Lean declarations | Axioms | Witness | Pending (not yet approved) | Remarks |
|---|---|---|---|---|---|---|---|
| L7-trichotomy | NOT-APPLICABLE | internal read recorded | `Erdos634.Draft.LaczFormal.RG.bz_L7_polygon`<br>`Erdos634.Draft.LaczFormal.RG.bz_L7_polygon_sharp` | all standard | - |  |  |
| L7-hexagon | NOT-APPLICABLE | none recorded | `Erdos634.Draft.LaczFormal.RG.hex_L7_counterexample` | all standard | - |  |  |
| L7-CaseO<br><sub>a project statement, not from any paper</sub> | PARTIAL | internal read recorded | `Erdos634.Draft.LaczFormal.CaseO.caseO_impossible_unc` | all standard | Possibly vacuous: Hypotheses unwitnessed; it is open whether they can hold, so the statement may be vacuous. |  |  |
| L7-CaseE | OPEN-MATH | none recorded | none | - | - |  |  |
| L7-NONREG | OPEN-MATH | none recorded | none | - | - |  |  |

## Details

Given for theorems, for every entry with a restriction, and for entries with notes. "Hypotheses" are the binders of proposition type exactly as Lean prints them (white space collapsed). Data binders (the tiling, angles, numbers) are not repeated. A short list can hide strong assumptions inside a structure or a definition: read those definitions too.

### L7-CaseO (a project statement, not from any paper)

* Entry `L7-CaseO`. Status: PARTIAL. Statement read: internal read recorded.
* Assumptions and limits: Assumes alpha irrational, TwoPiThreeData, no gamma angle at a corner, and a, c incommensurable. Records: it is open whether these can hold together.
* Witness: Possibly vacuous: Hypotheses unwitnessed; it is open whether they can hold, so the statement may be vacuous.

`Erdos634.Draft.LaczFormal.CaseO.caseO_impossible_unc` in `lean/Erdos634/Draft/LaczFormalBZL7p2.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hα : ¬∃ r, α = ↑r * Real.pi
  h : T.C.model.TwoPiThreeData α a b c
  hn : Erdos634.Draft.LaczFormal.RG.NoGammaCorner T.C T.P
  hac : ¬Erdos634.Draft.LaczFormal.Thm21.Comm a c
conclusion:
  ∃ dF eF, (∀ (i : Fin M), T.P.angle i = ↑(dF i) * α + ↑(eF i) * (Real.pi / 3)) ∧ ∀ (i : Fin M), Even (dF i)
```

### L7-CaseE

* Entry `L7-CaseE`. Status: OPEN-MATH. Statement read: none recorded.
* Assumptions and limits: No Lean statement: open question.
* Witness: -

### L7-NONREG

* Entry `L7-NONREG`. Status: OPEN-MATH. Statement read: none recorded.
* Assumptions and limits: No Lean statement: open question.
* Witness: -
