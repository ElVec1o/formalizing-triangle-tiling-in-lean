# M. Laczkovich, Combinatorica 10 (1990)

[Back to the index](../INDEX.md). How to check a row: [CHECKING.md](../CHECKING.md). All reads are internal; no outside check.

| Item | Status | Statement read | Lean declarations | Axioms | Witness | Pending (not yet approved) | Remarks |
|---|---|---|---|---|---|---|---|
| Theorem 1<br><sub>coordinates lie in a field</sub> | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Laczkovich.L1990F6c.abscissas_in_field`<br>`Erdos634.Laczkovich.L1990L.target_side_dirRel`<br>`Erdos634.Laczkovich.L1990NC3.laczkovich1990_thm1_simplePolygon` | all standard | `Erdos634.Laczkovich.L1990L.witness_one_tile`<br>`Erdos634.Laczkovich.L1990L.ladder_dirRel` |  | names follow the later record |
| Theorem 2<br><sub>coordinates lie in the cotangent field</sub> | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Laczkovich.L23W.coords_S`<br>`Erdos634.Laczkovich.L1990R.coords_in_cotField`<br>`Erdos634.Laczkovich.LaczComb2V.laczkovich1990_thm2_verbatim`<br>`Erdos634.Laczkovich.LaczComb2V.laczkovich1990_thm2_frame` | all standard | `Erdos634.Laczkovich.L1990E.witness_conj` |  | names follow the later record |
| Theorem 23<br><sub>which triangles tile a rectangle by similar copies</sub> | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Laczkovich.L23ZA.thm23_similar`<br>`Erdos634.Laczkovich.L23V.thm23_congruent` | all standard | `Erdos634.Laczkovich.L23WitA.witSim`<br>`Erdos634.Laczkovich.L23ZA.witness_thm23_similar` |  |  |
| Lemma 3 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Laczkovich.L1990Loc.lemma3_nc_print_simpleLoop` | all standard | Limited: The recorded witness is a convex region; no non-convex witness. |  |  |
| Lemma 6 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.Wk24L6Print.lemma6` | all standard | `Erdos634.Draft.Wk26L6Neg.lemma6_witness_neg` |  |  |
| Lemma 12 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.Wk27L12Final.laczkovich1990_lemma12`<br>`Erdos634.Draft.Wk29L12Inj.lemma12_noinj` | all standard | none recorded |  |  |
| Lemma 22 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.LaczWrapL22.lemma22_pgram` | all standard | none recorded |  |  |
| Lemma 8 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.Wk37L8.lemma8_mem`<br>`Erdos634.Draft.Wk37L8.lemma8_print` | all standard | none recorded |  |  |
| chain(26)-(29) | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Laczkovich.L23P.stepI_core`<br>`Erdos634.Laczkovich.L23U.thm23_arith`<br>`Erdos634.Laczkovich.L23A.quarter_frac_lemma` | all standard | none recorded |  |  |
| Lemma 19 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.Wk37L19C.lemma19` | all standard | none recorded |  |  |
| Theorem 5 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.Wk89.thm5_straight_print` | all standard | none recorded |  |  |
| Theorem 14 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.Wk57A.thm14_straight` | all standard | none recorded |  |  |
| Theorem 20 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.Wk42C.thm20_i`<br>`Erdos634.Draft.Wk46E.thm20_ii`<br>`Erdos634.Draft.Wk37T20.thm20_iii`<br>`Erdos634.Draft.Wk37T20.thm20_iv` | all standard | none recorded |  |  |
| Theorem 21 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.Wk54E.thm21` | all standard | none recorded |  |  |
| Corollary 15 | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.Wk79.cor15_loop`<br>`Erdos634.Draft.Wk79.cor15_convex` | all standard | none recorded |  |  |

## Details

Given for theorems, for every entry with a restriction, and for entries with notes. "Hypotheses" are the binders of proposition type exactly as Lean prints them (white space collapsed). Data binders (the tiling, angles, numbers) are not repeated. A short list can hide strong assumptions inside a structure or a definition: read those definitions too.

### Theorem 1 (coordinates lie in a field)

* Entry `L1990-Thm1`. Status: DONE; VERIFIED (internal). Statement read: internal read recorded.
* Assumptions and limits: The status record lists the ingredient theorems. The version 3.0 documents cite the single statement for simple polygons (laczkovich1990_thm1_simplePolygon), which is also listed here.
* Witness: `Erdos634.Laczkovich.L1990L.witness_one_tile`; `Erdos634.Laczkovich.L1990L.ladder_dirRel`
* Names: The project's status table lists other (different, weaker or abbreviated) declarations for this entry; the names given here are those of the later record.
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Laczkovich.L1990F6c.abscissas_in_field` in `lean/Erdos634/Draft/LaczFormal1990F6c.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hconv : Convex ℝ R.region
  hF : ∀ (i : Fin N), Erdos634.Laczkovich.L1990F5.SlopeIn F (R.tile i)
  hne : (Erdos634.Laczkovich.L1990F3.absc R).Nonempty
  h0 : (Erdos634.Laczkovich.L1990F3.absc R).min' hne ∈ F
  hp : (Erdos634.Laczkovich.L1990F3.absc R).max' hne ∈ F
  a : x ∈ Erdos634.Laczkovich.L1990F3.absc R
conclusion:
  x ∈ F
```

`Erdos634.Laczkovich.L1990L.target_side_dirRel` in `lean/Erdos634/Draft/LaczFormal1990L.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  Erdos634.Laczkovich.L1990G.DirRel (Erdos634.Laczkovich.L1990H.modelAngles D.model) (Erdos634.Laczkovich.L1990H.side D.target m) (Erdos634.Laczkovich.L1990H.side (D.tile j) l)
definition:
  Erdos634.Laczkovich.L1990G.DirRel := fun S u v => ∃ θ ∈ Erdos634.Laczkovich.L1990G.angleGroup S, Erdos634.Laczkovich.L1990G.RotPar θ u v
```

`Erdos634.Laczkovich.L1990NC3.laczkovich1990_thm1_simplePolygon` in `lean/Erdos634/Draft/L1990NC3J.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hn : 3 ≤ n
  hinj : Function.Injective P.v
  hreg : R.region = Erdos634.Draft.LaczFormal4E.loopRegion P
  hcorner : ∀ (i : Fin n), Erdos634.Draft.LaczFormal4E.oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0
conclusion:
  (∀ (e : Fin n) (j : Fin N) (l : Fin 3), Erdos634.Laczkovich.L1990G.DirRel (Erdos634.Laczkovich.L1990T1D.allAngles R) (P.v (e + 1) - P.v e) (Erdos634.Laczkovich.L1990H.side (R.tile j) l)) ∧ ∀ (i : Fin N) (k : Fin 3), (((R.tile i).pts k).ofLp 0 ∈ Erdos634.Laczkovich.L1990NC2.thm1PolyField2 R (fun i => P.v i) fun i => P.v (i + 1)) ∧ ((R.tile i).pts k).ofLp 1 ∈ Erdos634.Laczkovich.L1990NC2.thm1PolyField2 R (fun i => P.v i) fun i => P.v (i + 1)
```

### Theorem 2 (coordinates lie in the cotangent field)

* Entry `L1990-Thm2`. Status: DONE; VERIFIED (internal). Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: `Erdos634.Laczkovich.L1990E.witness_conj`
* Names: The project's status table lists other (different, weaker or abbreviated) declarations for this entry; the names given here are those of the later record.

`Erdos634.Laczkovich.L23W.coords_S` in `lean/Erdos634/Draft/LaczFormal23W.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hS : ∀ (i : Fin N) (k l : Fin 3), Erdos634.Laczkovich.L1990G.DirRel S (Erdos634.Laczkovich.L1990H.side (R.tile i) k) (Erdos634.Laczkovich.L1990H.side (R.tile i) l)
  hW : 0 < W
  hH : 0 < H
  hreg : R.region = Erdos634.Laczkovich.L1990N.Rect W H
  hWF : W ∈ Erdos634.Laczkovich.L23W.cotFieldS S
conclusion:
  ((R.tile i).pts k).ofLp v ∈ Erdos634.Laczkovich.L23W.cotFieldS S
```

`Erdos634.Laczkovich.L1990R.coords_in_cotField` in `lean/Erdos634/Draft/LaczFormal1990R.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hW : 0 < W
  hH : 0 < H
  hreg : C.region = Erdos634.Laczkovich.L1990N.Rect W H
  hWF : W ∈ Erdos634.Laczkovich.L1990L.cotFieldOf C.model
conclusion:
  ((C.tile i).pts k).ofLp v ∈ Erdos634.Laczkovich.L1990L.cotFieldOf C.model
```

`Erdos634.Laczkovich.LaczComb2V.laczkovich1990_thm2_verbatim` in `lean/Erdos634/Draft/LaczComb2VH.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hR : R.region = (convexHull ℝ) (Set.range v)
  hK : ∃ p ∈ Set.extremePoints ℝ R.region, ∃ q ∈ Set.extremePoints ℝ R.region, p ≠ q ∧ p.ofLp 0 ∈ Erdos634.Laczkovich.LaczComb2V.cotFieldA R ∧ p.ofLp 1 ∈ Erdos634.Laczkovich.LaczComb2V.cotFieldA R ∧ q.ofLp 0 ∈ Erdos634.Laczkovich.LaczComb2V.cotFieldA R ∧ q.ofLp 1 ∈ Erdos634.Laczkovich.LaczComb2V.cotFieldA R
conclusion:
  (∀ w ∈ Set.extremePoints ℝ R.region, w.ofLp 0 ∈ Erdos634.Laczkovich.LaczComb2V.cotFieldA R ∧ w.ofLp 1 ∈ Erdos634.Laczkovich.LaczComb2V.cotFieldA R) ∧ ∀ (i : Fin N) (k : Fin 3), ((R.tile i).pts k).ofLp 0 ∈ Erdos634.Laczkovich.LaczComb2V.cotFieldA R ∧ ((R.tile i).pts k).ofLp 1 ∈ Erdos634.Laczkovich.LaczComb2V.cotFieldA R
```

`Erdos634.Laczkovich.LaczComb2V.laczkovich1990_thm2_frame` in `lean/Erdos634/Draft/LaczComb2VWC.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hR : R.region = (convexHull ℝ) (Set.range v)
  hex : ∃ p ∈ Set.extremePoints ℝ R.region, ∃ q ∈ Set.extremePoints ℝ R.region, p ≠ q
conclusion:
  ∃ p q a b, ∃ (hab : a ^ 2 + b ^ 2 ≠ 0), p ∈ Set.extremePoints ℝ R.region ∧ q ∈ Set.extremePoints ℝ R.region ∧ (Erdos634.Laczkovich.LaczComb2V.simE p a b hab) p = Erdos634.CertCoord.mkPt 0 0 ∧ (Erdos634.Laczkovich.LaczComb2V.simE p a b hab) q = Erdos634.CertCoord.mkPt 1 0 ∧ (Erdos634.RegionDissection.mapRegionDissection (Erdos634.Laczkovich.LaczComb2V.simE p a b hab) R).region = (convexHull ℝ) (Set.range fun i => (Erdos634.Laczkovich.LaczComb2V.simE p a b hab) (v i)) ∧ Erdos634.Laczkovich.LaczComb2V.cotFieldA (Erdos634.RegionDissection.mapRegionDissection (Erdos634.Laczkovich.LaczComb2V.simE p a b hab) R) = Erdos634.Laczkovich.LaczComb2V.cotFieldA R ∧ (∀ w ∈ Set.extremePoints ℝ (Erdos634.RegionDissection.mapRegionDissection (Erdos634.Laczkovich.LaczComb2V.simE p a b hab) R).region, w.ofLp 0 ∈ Erdos634.Laczkovich.LaczComb2V.cotFieldA R ∧ w.ofLp 1 ∈ Erdos634.Laczkovich.LaczComb2V.cotFieldA R) ∧ ∀ (i : Fin N) (k : Fin 3), ((Erdos634.Laczkovich.LaczComb2V.simE p a b hab) ((R.tile i).pts k)).ofLp 0 ∈ Erdos634.Laczkovich.LaczComb2V.cotFieldA R ∧ ((Erdos634.Laczkovich.LaczComb2V.simE p a b hab) ((R.tile i).pts k)).ofLp 1 ∈ Erdos634.Laczkovich.LaczComb2V.cotFieldA R
```

### Theorem 23 (which triangles tile a rectangle by similar copies)

* Entry `L1990-Thm23`. Status: DONE; VERIFIED (internal). Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: `Erdos634.Laczkovich.L23WitA.witSim`; `Erdos634.Laczkovich.L23ZA.witness_thm23_similar`

`Erdos634.Laczkovich.L23ZA.thm23_similar` in `lean/Erdos634/Draft/LaczFormal23ZA.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hu : u ≠ 0
  hw : w ≠ 0
  hperp : u.ofLp 0 * w.ofLp 0 + u.ofLp 1 * w.ofLp 1 = 0
  hreg : C.region = Erdos634.Draft.LaczFormal.Thm21.pgramSet O u w
conclusion:
  (∃ l, Erdos634.TilePlacement.angleAt C.model l = Real.pi / 2) ∨ ∃ σ, Erdos634.Laczkovich.L23V.T4pi (Erdos634.TilePlacement.angleAt C.model (σ 0)) (Erdos634.TilePlacement.angleAt C.model (σ 1)) (Erdos634.TilePlacement.angleAt C.model (σ 2))
```

`Erdos634.Laczkovich.L23V.thm23_congruent` in `lean/Erdos634/Draft/LaczFormal23V.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hu : u ≠ 0
  hw : w ≠ 0
  hperp : u.ofLp 0 * w.ofLp 0 + u.ofLp 1 * w.ofLp 1 = 0
  hreg : C.region = Erdos634.Draft.LaczFormal.Thm21.pgramSet O u w
conclusion:
  (∃ l, Erdos634.TilePlacement.angleAt C.model l = Real.pi / 2) ∨ ∃ σ, Erdos634.Laczkovich.L23V.T4pi (Erdos634.TilePlacement.angleAt C.model (σ 0)) (Erdos634.TilePlacement.angleAt C.model (σ 1)) (Erdos634.TilePlacement.angleAt C.model (σ 2))
```

### Theorem 5

* Entry `L1990-Thm5`. Status: DONE; VERIFIED (internal). Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: none recorded
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.Wk89.thm5_straight_print` in `lean/Erdos634/Draft/Wk89D.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hccw : 0 < Erdos634.Draft.Wk25Shoe.shoe P.v
  hreg : R.region = Erdos634.Draft.LaczFormal4E.loopRegion P
  hphi : ∀ (i : Fin (m + 3)) (v : Fin 2), φ ⟨(P.v i).ofLp v, ⋯⟩ = (P.v i).ofLp v
conclusion:
  ∃ j, 2 ≤ {k | 0 < φ ⟨Erdos634.Laczkovich.L1990A.lcot ((R.tile j).angleAt k), ⋯⟩}.card
```

### Theorem 14

* Entry `L1990-Thm14`. Status: DONE; VERIFIED (internal). Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: none recorded
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.Wk57A.thm14_straight` in `lean/Erdos634/Draft/Wk57A.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hinj : Function.Injective P.v
  hreg : D.region = Erdos634.Draft.LaczFormal4E.loopRegion P
conclusion:
  IsAlgebraic (↥(Erdos634.Draft.Wk57A.Fall P)) (Erdos634.Laczkovich.L1990A.lcot (D.model.angleAt l))
```

### Theorem 20

* Entry `L1990-Thm20`. Status: DONE; VERIFIED (internal). Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: none recorded
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.Wk42C.thm20_i` in `lean/Erdos634/Draft/Wk42C.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hreg : D.region = P.carrier
  hE : Erdos634.Laczkovich9z3.IsSim r ⇑E
  hij : i ≠ j
  hi : Erdos634.Draft.Wk37L19C.RatPt (E (P.v i))
  hj : Erdos634.Draft.Wk37L19C.RatPt (E (P.v j))
  hT' : ∀ (k : Fin 3), T'.angleAt k = D.model.angleAt k
  hab : a ≠ b
  ha : Erdos634.Draft.Wk37L19C.RatPt (T'.pts a)
  hb : Erdos634.Draft.Wk37L19C.RatPt (T'.pts b)
conclusion:
  Erdos634.Draft.Wk42C.FPoly P ⇑E ≤ Erdos634.Draft.Wk37L19C.FP T' ∧ Erdos634.Draft.Wk37L19C.FP T' = Erdos634.Draft.Wk42A.cotField D.model
```

`Erdos634.Draft.Wk46E.thm20_ii` in `lean/Erdos634/Draft/Wk46E.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hreg : D.region = P.carrier
  hE : Erdos634.Laczkovich9z3.IsSim r ⇑E
  hij : i ≠ j
  hi : Erdos634.Draft.Wk37L19C.RatPt (E (P.v i))
  hj : Erdos634.Draft.Wk37L19C.RatPt (E (P.v j))
  hT' : ∀ (k : Fin 3), T'.angleAt k = D.model.angleAt k
  hab : a ≠ b
  ha : Erdos634.Draft.Wk37L19C.RatPt (T'.pts a)
  hb : Erdos634.Draft.Wk37L19C.RatPt (T'.pts b)
conclusion:
  Algebra.trdeg ℚ ↥(Erdos634.Draft.Wk42C.FPoly P ⇑E) = Algebra.trdeg ℚ ↥(Erdos634.Draft.Wk37L19C.FP T') ∧ Algebra.trdeg ℚ ↥(Erdos634.Draft.Wk37L19C.FP T') ≤ ↑(Erdos634.Draft.Wk37L19B.rAng (D.model.angleAt 0) (D.model.angleAt 1) (D.model.angleAt 2)) ∧ Erdos634.Draft.Wk37L19B.rAng (D.model.angleAt 0) (D.model.angleAt 1) (D.model.angleAt 2) ≤ 2
```

`Erdos634.Draft.Wk37T20.thm20_iii` in `lean/Erdos634/Draft/Wk37T20.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hreg : D.region = P.carrier
conclusion:
  Erdos634.Draft.Wk37T20.rPoly P.angle ≤ Erdos634.Draft.Wk37L19B.rAng (D.model.angleAt 0) (D.model.angleAt 1) (D.model.angleAt 2)
```

`Erdos634.Draft.Wk37T20.thm20_iv` in `lean/Erdos634/Draft/Wk37T20.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hreg : D.region = P.carrier
  h0 : Erdos634.Draft.Wk37T20.rPoly P.angle = 0
conclusion:
  Erdos634.Draft.Wk37L19B.rAng (D.model.angleAt 0) (D.model.angleAt 1) (D.model.angleAt 2) ≤ 1
```

### Theorem 21

* Entry `L1990-Thm21`. Status: DONE; VERIFIED (internal). Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: none recorded

`Erdos634.Draft.Wk54E.thm21` in `lean/Erdos634/Draft/Wk54E.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hreg : D.region = P.carrier
  hαβ : α ≤ β
  hβγ : β ≤ γ
  hang : ∃ σ, D.model.angleAt (σ 0) = α ∧ D.model.angleAt (σ 1) = β ∧ D.model.angleAt (σ 2) = γ
conclusion:
  (∃ i, Erdos634.Draft.Wk54A.InList21 α β γ (P.angle i)) ∨ Erdos634.Draft.Wk37T20.rPoly P.angle = Erdos634.Draft.Wk37L19B.rAng α β γ ∧ Erdos634.Draft.Wk37L19B.rAng α β γ ≤ 1
```
