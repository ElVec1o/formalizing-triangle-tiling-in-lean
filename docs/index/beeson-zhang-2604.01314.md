# M. Beeson and Y. X. Zhang, arXiv:2604.01314 (the entry Theorem 1.2 is Zhang's theorem as quoted there)

Item numbers follow arXiv version 1.

[Back to the index](../INDEX.md). How to check a row: [CHECKING.md](../CHECKING.md). All reads are internal; no outside check.

| Item | Status | Statement read | Lean declarations | Axioms | Witness | Pending (not yet approved) | Remarks |
|---|---|---|---|---|---|---|---|
| Theorem 1.1<br><sub>commensurability theorem</sub> | DONE | internal read recorded | `Erdos634.Draft.BeesonMap25b.z_t11` | all standard | `Erdos634.Draft.BeesonMap25b.witness_143_t53`<br>`Erdos634.Draft.BeesonMap25b.hyp_143` (not checked)<br>Limited: The declaration witness_143_t53 states only a conclusion. Erdos634.Draft.BeesonMap25b.hyp_143 states the hypotheses on a 143-tile tiling; that it matches every hypothesis needs a Lean type check. Caution (automatic text check): no listed witness has a dissection or tiling structure in its type (checked in Lean, through three levels of project definitions), although a listed theorem is about tilings. Such a declaration may state only a conclusion, an instance of part of the hypotheses, or hide the tiling inside a definition: read it and its proof before treating it as a witness. |  |  |
| Theorem 1.2 | DONE | internal read recorded | `Erdos634.Draft.ZhangRat9Printed.zhang_thm1_printed`<br>`Erdos634.Draft.ZhangThm1Full.zhang_thm1` | all standard | `Erdos634.Draft.ZhangRat9Printed.zhang_thm1_printed_wit` |  |  |
| Lemma 3.1<br><sub>parity at a flat vertex</sub> | PARTIAL | internal read recorded | `Erdos634.Draft.BeesonRF21.lemma31`<br>`Erdos634.Draft.BeesonRF21.parity_step`<br>`Erdos634.Draft.BeesonRF21.xcount_c`<br>`Erdos634.Draft.BeesonRF21.simpleFan_concl`<br>`Erdos634.Draft.BeesonRF21.c_count_even`<br>`Erdos634.Draft.BeesonRF25.lemma122_fan_v`<br>`Erdos634.Draft.BeesonRF25.lemma34_real_w`<br>`Erdos634.Draft.Wk84Z31.z_l31_interior`<br>`Erdos634.Draft.Wk86G.z_l31_boundary` | all standard | Limited: Records: no real-vertex witness was extracted for the fan-level form. |  |  |
| Lemma 3.2<br><sub>parity at a simple vertex</sub> | PARTIAL | none recorded | `Erdos634.Draft.BeesonRF21.lemma32`<br>`Erdos634.Draft.BeesonRF21.star_a_count_odd`<br>`Erdos634.Draft.BeesonRF21.starFan_counterexample`<br>`Erdos634.Draft.BeesonRF21.simpleFan2_hyp` | all standard | none recorded |  |  |
| Lemma 3.4 | DONE | internal read recorded | `Erdos634.Draft.Wk84Z.z_l34` | all standard | `Erdos634.Draft.Wk86A.z_witness_143` |  | names follow the later record |
| Lemma 3.5 | DONE | internal read recorded | `Erdos634.Draft.Wk84Z.z_l35` | all standard | `Erdos634.Draft.Wk86A.z_witness_143` |  | names follow the later record |
| Lemma 3.6 | DONE | internal read recorded | `Erdos634.BeesonMap24.z_l36` | all standard | none recorded |  |  |
| Theorem 3.7<br><sub>relations between sides, 2 pi/3 tile</sub> | DONE | internal read recorded | `Erdos634.Draft.Wk84Z.z_t37` | all standard | `Erdos634.Draft.Wk86A.z_witness_143` |  | names follow the later record |
| Lemma 4.1<br><sub>pairing of internal longest edges</sub> | PARTIAL | none recorded | `Erdos634.Draft.BeesonZ41.c_count_eq`<br>`Erdos634.Draft.BeesonZ41.c_pairing`<br>`Erdos634.Draft.BeesonZ41.lemma41` | all standard | `Erdos634.Draft.BeesonZ41.wit41` | New Lean theorems (modules Wk22Z41*) address the recorded blocker. No statement read yet; the status stays PARTIAL. |  |
| Lemma 4.2<br><sub>form of segment directions</sub> | PARTIAL | none recorded | `Erdos634.Draft.BeesonZ41.reach_inA`<br>`Erdos634.Draft.BeesonZ41.reach_unique` | all standard | `Erdos634.Draft.BeesonZ41.wit42` | New Lean theorems (module Wk22Z42Real) address the recorded blocker. No statement read yet; the status stays PARTIAL. |  |
| Lemma 4.3 | DONE | internal read recorded | `Erdos634.Draft.BeesonMap18b.phi_mul` | all standard | none recorded |  |  |
| Lemma 4.4 | DONE | internal read recorded | `Erdos634.Draft.BeesonMap30aZ.lemma44_poly`<br>`Erdos634.Draft.BeesonMap30aZ.lemma44_cd` | all standard | `Erdos634.Draft.BeesonMap30aZ.wit_lemma44` |  |  |
| Lemma 5.1<br><sub>parallelograms and kites carry zero invariant</sub> | PARTIAL | none recorded | `Erdos634.Draft.BeesonZ51.tile_pair_zero` | all standard | none recorded | New Lean theorems (modules Wk22Z51*): paired tiles only; the summation and Theorems 5.2, 5.3 are not done. No statement read yet; the status stays PARTIAL. |  |
| Theorem 5.2<br><sub>commensurable sides, 2 pi/3 tile</sub> | DONE<br>VERIFIED (internal) | internal read recorded | `Erdos634.Draft.Wk24Z52Print.z_t52`<br>`Erdos634.Draft.E120Irr.twoPiThree_commensurable` (not checked)<br>`Erdos634.Draft.LaczFormal.RG.bz_thm52` | 2 of 3 checked | `Erdos634.Draft.Wk24Z52Print.witness_1215_t52`<br>`Erdos634.Draft.Wk24Z52Print.hyp_1215` (not checked)<br>`Erdos634.Draft.E120Witness.witness_commensurable` (not checked)<br>Limited: witness_1215_t52 states only a conclusion. Wk24Z52Print.hyp_1215 states the hypotheses on a 1215-tile tiling, and E120Witness.witness_commensurable applies the second listed theorem to it; both need a Lean type check. Caution (automatic text check): no listed witness has a dissection or tiling structure in its type (checked in Lean, through three levels of project definitions), although a listed theorem is about tilings. Such a declaration may state only a conclusion, an instance of part of the hypotheses, or hide the tiling inside a definition: read it and its proof before treating it as a witness. |  | names follow the later record |
| Theorem 5.3<br><sub>main consequence of Section 5</sub> | DONE | internal read recorded | `Erdos634.Draft.BeesonMap25b.z_t53` | all standard | `Erdos634.Draft.BeesonMap25b.hyp_143` (not checked)<br>`Erdos634.Draft.BeesonMap25b.witness_143_t53`<br>Limited: hyp_143 (hypotheses on a 143-tile tiling) and witness_143_t53 (conclusion) are listed; the match with every hypothesis needs a Lean type check. Caution (automatic text check): no listed witness has a dissection or tiling structure in its type (checked in Lean, through three levels of project definitions), although a listed theorem is about tilings. Such a declaration may state only a conclusion, an instance of part of the hypotheses, or hide the tiling inside a definition: read it and its proof before treating it as a witness. |  |  |
| Lemma 3.5(1) | PARTIAL | internal read recorded | `Erdos634.Draft.BeesonZ22.balance`<br>`Erdos634.Draft.BeesonZ22.table3` | all standard | `Erdos634.Draft.BeesonZ22.wit_one_center`<br>`Erdos634.Draft.BeesonZ22.wit_star_centers` |  |  |
| Lemma 3.5b<br><sub>contradiction step of Lemma 3.5</sub> | PARTIAL | none recorded | `Erdos634.Draft.BeesonZ35.sum_f_zero`<br>`Erdos634.Draft.BeesonZ35.lemma35_contra` | all standard | `Erdos634.Draft.BeesonZ35.wit_hb` |  |  |

## Details

Given for theorems, for every entry with a restriction, and for entries with notes. "Hypotheses" are the binders of proposition type exactly as Lean prints them (white space collapsed). Data binders (the tiling, angles, numbers) are not repeated. A short list can hide strong assumptions inside a structure or a definition: read those definitions too.

### Theorem 1.1 (commensurability theorem)

* Entry `Z-T1.1`. Status: DONE. Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: `Erdos634.Draft.BeesonMap25b.witness_143_t53`; `Erdos634.Draft.BeesonMap25b.hyp_143` (not checked); Limited: The declaration witness_143_t53 states only a conclusion. Erdos634.Draft.BeesonMap25b.hyp_143 states the hypotheses on a 143-tile tiling; that it matches every hypothesis needs a Lean type check. Caution (automatic text check): no listed witness has a dissection or tiling structure in its type (checked in Lean, through three levels of project definitions), although a listed theorem is about tilings. Such a declaration may state only a conclusion, an instance of part of the hypotheses, or hide the tiling inside a definition: read it and its proof before treating it as a witness.
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.BeesonMap25b.z_t11` in `lean/Erdos634/Draft/BeesonMap25b.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  h : D.model.TwoPiThreeData α a b c
  hnc : ¬Erdos634.Draft.LaczFormal.CommAngles D.model
  hNS : Erdos634.Draft.LaczFormal.RG.NotSim D
conclusion:
  Erdos634.Draft.LaczFormal.Thm21.Comm a b ∧ Erdos634.Draft.LaczFormal.Thm21.Comm a c
```

### Theorem 1.2

* Entry `Z-T1.2`. Status: DONE. Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: `Erdos634.Draft.ZhangRat9Printed.zhang_thm1_printed_wit`
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.ZhangRat9Printed.zhang_thm1_printed` in `lean/Erdos634/Draft/ZhangRat9Printed.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hnc : ¬∀ (k : Fin 3), ∃ r, D.model.angleAt k = ↑r * Real.pi
  hns : ¬Erdos634.Draft.TheoremPConditional.SimilarTM D
  hnr : ∀ (k : Fin 3), D.model.angleAt k ≠ Real.pi / 2
conclusion:
  Erdos634.Draft.LaczFormal.Thm21.Comm (D.model.oppLen i) (D.model.oppLen j)
definition:
  Erdos634.Draft.LaczFormal.Thm21.Comm := fun x y => ∃ p q, 0 < p ∧ 0 < q ∧ ↑p * x = ↑q * y
```

`Erdos634.Draft.ZhangThm1Full.zhang_thm1` in `lean/Erdos634/Draft/ZhangThm1Full.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hirr : ∃ k, Erdos634.Draft.TheoremPConditional.IrrPi (D.model.angleAt k)
  hns : ¬Erdos634.Draft.TheoremPConditional.SimilarTM D
  hnr : ∀ (k : Fin 3), D.model.angleAt k ≠ Real.pi / 2
conclusion:
  Erdos634.Draft.LaczFormal.Thm21.Comm (D.model.oppLen 0) (D.model.oppLen 1) ∧ Erdos634.Draft.LaczFormal.Thm21.Comm (D.model.oppLen 0) (D.model.oppLen 2)
```

### Lemma 3.1 (parity at a flat vertex)

* Entry `Z-L3.1`. Status: PARTIAL. Statement read: internal read recorded.
* Assumptions and limits: Partial: the parity step in an abstract fan, and real-dissection forms at interior and boundary points under the stated local edge data (alpha irrational). The extension to a maximal segment as printed is not complete.
* Witness: Limited: Records: no real-vertex witness was extracted for the fan-level form.
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.BeesonRF21.lemma31` in `lean/Erdos634/Draft/BeesonRF21A.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hn : 1 ≤ n
  hvt : Erdos634.Draft.BeesonRF21.PiVertexFan t n
  h0 : (t 0).left = Erdos634.Draft.BeesonRF21.Edge.c
  hl : (t (n - 1)).right = Erdos634.Draft.BeesonRF21.Edge.a ∨ (t (n - 1)).right = Erdos634.Draft.BeesonRF21.Edge.b
conclusion:
  ∃ j, 1 ≤ j ∧ j < n ∧ ((t (j - 1)).right = Erdos634.Draft.BeesonRF21.Edge.c ∧ ((t j).left = Erdos634.Draft.BeesonRF21.Edge.a ∨ (t j).left = Erdos634.Draft.BeesonRF21.Edge.b) ∨ ((t (j - 1)).right = Erdos634.Draft.BeesonRF21.Edge.a ∨ (t (j - 1)).right = Erdos634.Draft.BeesonRF21.Edge.b) ∧ (t j).left = Erdos634.Draft.BeesonRF21.Edge.c)
```

`Erdos634.Draft.BeesonRF21.parity_step` in `lean/Erdos634/Draft/BeesonRF21A.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hn : 1 ≤ n
  h0 : (t 0).left = X
  hl : (t (n - 1)).right ≠ X
  heven : Even (Erdos634.Draft.BeesonRF21.xcount t X n)
conclusion:
  ∃ j, 1 ≤ j ∧ j < n ∧ ¬((t (j - 1)).right = X ↔ (t j).left = X)
```

`Erdos634.Draft.BeesonRF21.xcount_c` in `lean/Erdos634/Draft/BeesonRF21A.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  Erdos634.Draft.BeesonRF21.xcount t Erdos634.Draft.BeesonRF21.Edge.c n = Erdos634.Draft.BeesonRF21.cnt t n Erdos634.Draft.BeesonRF21.Kind.al + Erdos634.Draft.BeesonRF21.cnt t n Erdos634.Draft.BeesonRF21.Kind.be
```

`Erdos634.Draft.BeesonRF21.simpleFan_concl` in `lean/Erdos634/Draft/BeesonRF21A.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  ∃ j, 1 ≤ j ∧ j < 3 ∧ ((Erdos634.Draft.BeesonRF21.simpleFan (j - 1)).right = Erdos634.Draft.BeesonRF21.Edge.c ∧ ((Erdos634.Draft.BeesonRF21.simpleFan j).left = Erdos634.Draft.BeesonRF21.Edge.a ∨ (Erdos634.Draft.BeesonRF21.simpleFan j).left = Erdos634.Draft.BeesonRF21.Edge.b) ∨ ((Erdos634.Draft.BeesonRF21.simpleFan (j - 1)).right = Erdos634.Draft.BeesonRF21.Edge.a ∨ (Erdos634.Draft.BeesonRF21.simpleFan (j - 1)).right = Erdos634.Draft.BeesonRF21.Edge.b) ∧ (Erdos634.Draft.BeesonRF21.simpleFan j).left = Erdos634.Draft.BeesonRF21.Edge.c)
```

`Erdos634.Draft.BeesonRF21.c_count_even` in `lean/Erdos634/Draft/BeesonRF21C.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hγ : Erdos634.BeesonMap22a.mA D (ρ 2) = 2 * Real.pi / 3
  hirr : ∀ (r : ℚ), Erdos634.BeesonMap22a.mA D (ρ 0) ≠ ↑r * Real.pi
  hs : s = 1 ∨ s = 2
  hsum : ∑ i, (D.tile i).localAngle p = ↑s * Real.pi
  hv : ∃ i j, (D.tile i).pts j = p
conclusion:
  Even (Erdos634.Draft.BeesonZ61.nk D p (ρ 0) + Erdos634.Draft.BeesonZ61.nk D p (ρ 1))
```

`Erdos634.Draft.BeesonRF25.lemma122_fan_v` in `lean/Erdos634/Draft/BeesonRF25A.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hR : Erdos634.BeesonMap22a.mA D kR = 2 * Real.pi / 3
  hirr : ¬∃ q, Erdos634.BeesonMap22a.mA D (kR + 1) = ↑q * Real.pi
  hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2))
  hs : Erdos634.Draft.LaczFormal.Graph.Par (F.p s) u
  ht : Erdos634.Draft.LaczFormal.Graph.Par (F.q t) (-u.1, -u.2)
  hvs : ∃ k, (D.tile ↑s).pts k = V
  hend : Erdos634.Draft.LaczFormal.Graph.nsq (F.p s) ≠ c ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.q t) = c ^ 2 ∨ Erdos634.Draft.LaczFormal.Graph.nsq (F.p s) = c ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.q t) ≠ c ^ 2
conclusion:
  ∃ a r, ∃ j < r, ∃ y z, F.e (a + j) = Sum.inl y ∧ F.e (a + j + 1) = Sum.inl z ∧ (Erdos634.Draft.LaczFormal.Graph.nsq (F.q y) = c ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.p z) ≠ c ^ 2 ∨ Erdos634.Draft.LaczFormal.Graph.nsq (F.q y) ≠ c ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.p z) = c ^ 2) ∧ (∃ k, (D.tile ↑y).pts k = V) ∧ (∃ k, (D.tile ↑z).pts k = V) ∧ 0 < Erdos634.Draft.LaczFormal.Graph.crs (F.p s) (F.q y)
```

`Erdos634.Draft.BeesonRF25.lemma34_real_w` in `lean/Erdos634/Draft/BeesonRF25B.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hR : Erdos634.BeesonMap22a.mA D kR = 2 * Real.pi / 3
  hirr : ¬∃ q, Erdos634.BeesonMap22a.mA D (kR + 1) = ↑q * Real.pi
  hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2))
  hL : Erdos634.Draft.BeesonL84.LinkUse D.toDissection c X Y
conclusion:
  Y ∈ interior D.target.carrier ∧ ∃ F y z, Erdos634.Draft.LaczFormal.Graph.Par (F.p z) (F.q y) ∧ (Erdos634.Draft.LaczFormal.Graph.nsq (F.q y) = c ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.p z) ≠ c ^ 2 ∨ Erdos634.Draft.LaczFormal.Graph.nsq (F.q y) ≠ c ^ 2 ∧ Erdos634.Draft.LaczFormal.Graph.nsq (F.p z) = c ^ 2) ∧ (∃ k, (D.tile ↑y).pts k = Y) ∧ (∃ k, (D.tile ↑z).pts k = Y) ∧ ∀ (d : Erdos634.Geometry.Plane), Erdos634.Draft.LaczFormal.Graph.toV2 d = F.q y → ∀ (x : ℝ), 0 < x → Erdos634.Draft.BeesonL71.LeftMax D.toDissection Y (Y + x • d)
```

`Erdos634.Draft.Wk84Z31.z_l31_interior` in `lean/Erdos634/Draft/Wk84Z31.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hu : u ≠ 0
  hQ : Q ∈ interior D.target.carrier
  hR : Erdos634.BeesonMap22a.mA D kR = 2 * Real.pi / 3
  hirr : ¬∃ q, Erdos634.BeesonMap22a.mA D (kR + 1) = ↑q * Real.pi
  hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2))
  hs : Erdos634.Draft.Wk84Z31.EdgeAt D s Q u c 1
  ht : Erdos634.Draft.Wk84Z31.EdgeAt D t Q (-u) e (-1)
  he : e ≠ c
conclusion:
  ∃ w, 0 < Erdos634.Geometry.cross u w ∧ ∃ y z, y ≠ z ∧ ∃ ey ez, Erdos634.Draft.Wk84Z31.EdgeAt D y Q w ey (-1) ∧ Erdos634.Draft.Wk84Z31.EdgeAt D z Q w ez 1 ∧ (ey = c ∧ ez ≠ c ∨ ey ≠ c ∧ ez = c)
```

`Erdos634.Draft.Wk86G.z_l31_boundary` in `lean/Erdos634/Draft/Wk86G.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hu : u ≠ 0
  h0 : (D.target.basis.coord m) Q = 0
  hpos : ∀ (j : Fin 3), j ≠ m → 0 < (D.target.basis.coord j) Q
  hR : Erdos634.BeesonMap22a.mA D kR = 2 * Real.pi / 3
  hirr : ¬∃ q, Erdos634.BeesonMap22a.mA D (kR + 1) = ↑q * Real.pi
  hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2))
  hs : Erdos634.Draft.Wk84Z31.EdgeAt D s Q u c 1
  ht : Erdos634.Draft.Wk84Z31.EdgeAt D t Q (-u) e (-1)
  he : e ≠ c
conclusion:
  ∃ w, 0 < Erdos634.Geometry.cross u w ∧ ∃ y z, y ≠ z ∧ ∃ ey ez, Erdos634.Draft.Wk84Z31.EdgeAt D y Q w ey (-1) ∧ Erdos634.Draft.Wk84Z31.EdgeAt D z Q w ez 1 ∧ (ey = c ∧ ez ≠ c ∨ ey ≠ c ∧ ez = c)
```

### Lemma 3.2 (parity at a simple vertex)

* Entry `Z-L3.2`. Status: PARTIAL. Statement read: none recorded.
* Assumptions and limits: Partial: abstract fan model only.
* Witness: none recorded

`Erdos634.Draft.BeesonRF21.lemma32` in `lean/Erdos634/Draft/BeesonRF21A.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hn : 1 ≤ n
  hvt : Erdos634.Draft.BeesonRF21.cnt t n Erdos634.Draft.BeesonRF21.Kind.al = 1 ∧ Erdos634.Draft.BeesonRF21.cnt t n Erdos634.Draft.BeesonRF21.Kind.be = 1 ∧ Erdos634.Draft.BeesonRF21.cnt t n Erdos634.Draft.BeesonRF21.Kind.ga = 1
  h0 : (t 0).left = Erdos634.Draft.BeesonRF21.Edge.a
  hl : (t (n - 1)).right = Erdos634.Draft.BeesonRF21.Edge.b ∨ (t (n - 1)).right = Erdos634.Draft.BeesonRF21.Edge.c
conclusion:
  ∃ j, 1 ≤ j ∧ j < n ∧ ((t (j - 1)).right = Erdos634.Draft.BeesonRF21.Edge.a ∧ ((t j).left = Erdos634.Draft.BeesonRF21.Edge.b ∨ (t j).left = Erdos634.Draft.BeesonRF21.Edge.c) ∨ ((t (j - 1)).right = Erdos634.Draft.BeesonRF21.Edge.b ∨ (t (j - 1)).right = Erdos634.Draft.BeesonRF21.Edge.c) ∧ (t j).left = Erdos634.Draft.BeesonRF21.Edge.a)
```

`Erdos634.Draft.BeesonRF21.star_a_count_odd` in `lean/Erdos634/Draft/BeesonRF21A.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  h : Erdos634.Draft.BeesonRF21.cnt t n Erdos634.Draft.BeesonRF21.Kind.al = 3 ∧ Erdos634.Draft.BeesonRF21.cnt t n Erdos634.Draft.BeesonRF21.Kind.be = 3 ∧ Erdos634.Draft.BeesonRF21.cnt t n Erdos634.Draft.BeesonRF21.Kind.ga = 0
conclusion:
  ¬Even (Erdos634.Draft.BeesonRF21.xcount t Erdos634.Draft.BeesonRF21.Edge.a n)
```

`Erdos634.Draft.BeesonRF21.starFan_counterexample` in `lean/Erdos634/Draft/BeesonRF21A.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  (Erdos634.Draft.BeesonRF21.cnt Erdos634.Draft.BeesonRF21.starFan 6 Erdos634.Draft.BeesonRF21.Kind.al = 3 ∧ Erdos634.Draft.BeesonRF21.cnt Erdos634.Draft.BeesonRF21.starFan 6 Erdos634.Draft.BeesonRF21.Kind.be = 3 ∧ Erdos634.Draft.BeesonRF21.cnt Erdos634.Draft.BeesonRF21.starFan 6 Erdos634.Draft.BeesonRF21.Kind.ga = 0) ∧ (Erdos634.Draft.BeesonRF21.starFan 0).left = Erdos634.Draft.BeesonRF21.Edge.a ∧ (Erdos634.Draft.BeesonRF21.starFan 5).right = Erdos634.Draft.BeesonRF21.Edge.b ∧ ∀ (j : ℕ), 1 ≤ j → j < 6 → ((Erdos634.Draft.BeesonRF21.starFan (j - 1)).right = Erdos634.Draft.BeesonRF21.Edge.a ∨ (Erdos634.Draft.BeesonRF21.starFan (j - 1)).right = Erdos634.Draft.BeesonRF21.Edge.b ∨ (Erdos634.Draft.BeesonRF21.starFan (j - 1)).right = Erdos634.Draft.BeesonRF21.Edge.c) ∧ (Erdos634.Draft.BeesonRF21.starFan (j - 1)).right = (Erdos634.Draft.BeesonRF21.starFan j).left
```

`Erdos634.Draft.BeesonRF21.simpleFan2_hyp` in `lean/Erdos634/Draft/BeesonRF21A.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  (Erdos634.Draft.BeesonRF21.cnt Erdos634.Draft.BeesonRF21.simpleFan2 3 Erdos634.Draft.BeesonRF21.Kind.al = 1 ∧ Erdos634.Draft.BeesonRF21.cnt Erdos634.Draft.BeesonRF21.simpleFan2 3 Erdos634.Draft.BeesonRF21.Kind.be = 1 ∧ Erdos634.Draft.BeesonRF21.cnt Erdos634.Draft.BeesonRF21.simpleFan2 3 Erdos634.Draft.BeesonRF21.Kind.ga = 1) ∧ (Erdos634.Draft.BeesonRF21.simpleFan2 0).left = Erdos634.Draft.BeesonRF21.Edge.a ∧ (Erdos634.Draft.BeesonRF21.simpleFan2 (3 - 1)).right = Erdos634.Draft.BeesonRF21.Edge.c
```

### Theorem 3.7 (relations between sides, 2 pi/3 tile)

* Entry `Z-T3.7`. Status: DONE. Statement read: internal read recorded.
* Assumptions and limits: Records: proved by another route than the paper's.
* Witness: `Erdos634.Draft.Wk86A.z_witness_143`
* Names: The project's status table lists other (different, weaker or abbreviated) declarations for this entry; the names given here are those of the later record.
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.Wk84Z.z_t37` in `lean/Erdos634/Draft/Wk84Z.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  h : D.model.TwoPiThreeData α a b c
  hnc : ¬Erdos634.Draft.LaczFormal.CommAngles D.model
  hNS : Erdos634.Draft.LaczFormal.RG.NotSim D
conclusion:
  Erdos634.Draft.LaczFormal.Thm21.Comm a b ∧ Erdos634.Draft.LaczFormal.Thm21.Comm a c ∨ Erdos634.Draft.Wk84Z.CondI D c ∧ Erdos634.Draft.Wk84Z.CondII D α
```

### Lemma 4.1 (pairing of internal longest edges)

* Entry `Z-L4.1`. Status: PARTIAL. Statement read: none recorded.
* Assumptions and limits: Partial: for an abstract family of supported edges satisfying the side-length balance on each segment; that a tiling supplies such a family is a hypothesis.
* Witness: `Erdos634.Draft.BeesonZ41.wit41`
* **Pending (not yet approved; does not change the status above):** New Lean theorems (modules Wk22Z41*) address the recorded blocker. No statement read yet; the status stays PARTIAL.
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.BeesonZ41.c_count_eq` in `lean/Erdos634/Draft/BeesonZ41.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  ha : 0 < a
  hb : 0 < b
  hab : ∃ q, a / b = ↑q
  hc : ¬∃ q, c / a = ↑q
  h : ↑x * a + ↑y * b + ↑z * c = ↑x' * a + ↑y' * b + ↑z' * c
conclusion:
  z = z'
```

`Erdos634.Draft.BeesonZ41.c_pairing` in `lean/Erdos634/Draft/BeesonZ41.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hlen : ∀ (u : U), len u = ![a, b, c] (kind u)
  hsum : ∀ (s : S), ∑ u with seg u = s ∧ side u = true, len u = ∑ u with seg u = s ∧ side u = false, len u
  hcount : ∀ (s : S), ∑ u with seg u = s ∧ side u = true, len u = ∑ u with seg u = s ∧ side u = false, len u → {u | seg u = s ∧ side u = true ∧ kind u = 2}.card = {u | seg u = s ∧ side u = false ∧ kind u = 2}.card
conclusion:
  ∃ σ, ∀ (u : U), kind u = 2 → kind (σ u) = 2 ∧ σ (σ u) = u ∧ seg (σ u) = seg u ∧ side (σ u) ≠ side u
```

`Erdos634.Draft.BeesonZ41.lemma41` in `lean/Erdos634/Draft/BeesonZ41.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  ha : 0 < a
  hb : 0 < b
  hab : ∃ q, a / b = ↑q
  hc : ¬∃ q, c / a = ↑q
  hlen : ∀ (u : U), len u = ![a, b, c] (kind u)
  hsum : ∀ (s : S), ∑ u with seg u = s ∧ side u = true, len u = ∑ u with seg u = s ∧ side u = false, len u
conclusion:
  ∃ σ, ∀ (u : U), kind u = 2 → kind (σ u) = 2 ∧ σ (σ u) = u ∧ seg (σ u) = seg u ∧ side (σ u) ≠ side u
```

`Erdos634.Draft.Wk22Z41Tiles.lemma41_tiles` [pending] in `lean/Erdos634/Draft/Wk22Z41Tiles.lean`: hypotheses not extracted, axioms not checked.

`Erdos634.Draft.Wk22Z41Real.lemma41_edges` [pending] in `lean/Erdos634/Draft/Wk22Z41Real.lean`: hypotheses not extracted, axioms not checked.

`Erdos634.Draft.Wk22Z41Tiles.lemma41_witness` [pending] in `lean/Erdos634/Draft/Wk22Z41Tiles.lean`: hypotheses not extracted, axioms not checked.

### Lemma 4.2 (form of segment directions)

* Entry `Z-L4.2`. Status: PARTIAL. Statement read: none recorded.
* Assumptions and limits: Partial: for the inductively defined set Reach of directions; that every tiling segment lies in it is not proved here.
* Witness: `Erdos634.Draft.BeesonZ41.wit42`
* **Pending (not yet approved; does not change the status above):** New Lean theorems (module Wk22Z42Real) address the recorded blocker. No statement read yet; the status stays PARTIAL.

`Erdos634.Draft.BeesonZ41.reach_inA` in `lean/Erdos634/Draft/BeesonZ41.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  h : Erdos634.Draft.BeesonZ41.Reach α θ
conclusion:
  Erdos634.Draft.BeesonMap18b.InA α θ
definition:
  Erdos634.Draft.BeesonMap18b.InA := fun α θ => ∃ j k, θ = ↑j * (Real.pi / 3) + ↑k * α
```

`Erdos634.Draft.BeesonZ41.reach_unique` in `lean/Erdos634/Draft/BeesonZ41.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hα : ¬∃ q, α = ↑q * Real.pi
  h : Erdos634.Draft.BeesonZ41.Reach α θ
conclusion:
  ∃! p, ∃ m, θ = ↑↑p.1 * (Real.pi / 3) + ↑p.2 * α + 2 * Real.pi * ↑m
```

`Erdos634.Draft.Wk22Z42Real.lemma42_triangle` [pending] in `lean/Erdos634/Draft/Wk22Z42Real.lean`: hypotheses not extracted, axioms not checked.

`Erdos634.Draft.Wk22Z42Real.lemma42_region` [pending] in `lean/Erdos634/Draft/Wk22Z42Real.lean`: hypotheses not extracted, axioms not checked.

`Erdos634.Draft.Wk22Z42Real.lemma42_witness` [pending] in `lean/Erdos634/Draft/Wk22Z42Real.lean`: hypotheses not extracted, axioms not checked.

### Lemma 5.1 (parallelograms and kites carry zero invariant)

* Entry `Z-L5.1`. Status: PARTIAL. Statement read: none recorded.
* Assumptions and limits: Partial: the cancellation for one glued pair of tile orientations.
* Witness: none recorded
* **Pending (not yet approved; does not change the status above):** New Lean theorems (modules Wk22Z51*): paired tiles only; the summation and Theorems 5.2, 5.3 are not done. No statement read yet; the status stays PARTIAL.
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.BeesonZ51.tile_pair_zero` in `lean/Erdos634/Draft/BeesonZ51.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hα : ¬∃ r, α = ↑r * Real.pi
conclusion:
  Erdos634.Draft.BeesonZ51.tilePhi α hα a b c o₁ θ + Erdos634.Draft.BeesonZ51.tilePhi α hα a b c o₂ (θ + ↑Real.pi) = 0
```

`Erdos634.Draft.Wk22Z51Real.z51_pair` [pending] in `lean/Erdos634/Draft/Wk22Z51Real.lean`: hypotheses not extracted, axioms not checked.

`Erdos634.Draft.Wk22Z51Real.phi_exists` [pending] in `lean/Erdos634/Draft/Wk22Z51Real.lean`: hypotheses not extracted, axioms not checked.

`Erdos634.Draft.Wk22Z51Wit.z51_witness` [pending] in `lean/Erdos634/Draft/Wk22Z51Wit.lean`: hypotheses not extracted, axioms not checked.

### Theorem 5.2 (commensurable sides, 2 pi/3 tile)

* Entry `Z-T5.2`. Status: DONE; VERIFIED (internal). Statement read: internal read recorded.
* Assumptions and limits: Records: Wk24Z52Print.z_t52 is the printed-form statement; its proof uses an invariant argument instead of the paper's.
* Witness: `Erdos634.Draft.Wk24Z52Print.witness_1215_t52`; `Erdos634.Draft.Wk24Z52Print.hyp_1215` (not checked); `Erdos634.Draft.E120Witness.witness_commensurable` (not checked); Limited: witness_1215_t52 states only a conclusion. Wk24Z52Print.hyp_1215 states the hypotheses on a 1215-tile tiling, and E120Witness.witness_commensurable applies the second listed theorem to it; both need a Lean type check. Caution (automatic text check): no listed witness has a dissection or tiling structure in its type (checked in Lean, through three levels of project definitions), although a listed theorem is about tilings. Such a declaration may state only a conclusion, an instance of part of the hypotheses, or hide the tiling inside a definition: read it and its proof before treating it as a witness.
* Names: The project's status table lists other (different, weaker or abbreviated) declarations for this entry; the names given here are those of the later record.
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.Wk24Z52Print.z_t52` in `lean/Erdos634/Draft/Wk24Z52Print.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  h : D.model.TwoPiThreeData α a b c
  hnc : ¬Erdos634.Draft.LaczFormal.CommAngles D.model
  hE : ∀ (k : Fin 3), D.target.angleAt k = Real.pi / 3
conclusion:
  Erdos634.Draft.LaczFormal.Thm21.Comm a b ∧ Erdos634.Draft.LaczFormal.Thm21.Comm a c ∧ Erdos634.Draft.LaczFormal.Thm21.Comm b c
```

`Erdos634.Draft.E120Irr.twoPiThree_commensurable` in `lean/Erdos634/Draft/E120Irr.lean`: hypotheses not extracted, axioms not checked.

`Erdos634.Draft.LaczFormal.RG.bz_thm52` in `lean/Erdos634/Draft/LaczFormalBZ6.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hα : ¬∃ r, α = ↑r * Real.pi
  h : D.model.TwoPiThreeData α a b c
  heq : ∀ (j : Fin 3), dist (D.target.pts j) (D.target.pts (j + 1)) = dist (D.target.pts 0) (D.target.pts 1)
conclusion:
  Erdos634.Draft.LaczFormal.Thm21.Comm a b ∧ Erdos634.Draft.LaczFormal.Thm21.Comm a c
```

### Theorem 5.3 (main consequence of Section 5)

* Entry `Z-T5.3`. Status: DONE. Statement read: internal read recorded.
* No prose summary of the assumptions is given for this entry; the hypotheses Lean prints are listed below. Compare them with the paper.
* Witness: `Erdos634.Draft.BeesonMap25b.hyp_143` (not checked); `Erdos634.Draft.BeesonMap25b.witness_143_t53`; Limited: hyp_143 (hypotheses on a 143-tile tiling) and witness_143_t53 (conclusion) are listed; the match with every hypothesis needs a Lean type check. Caution (automatic text check): no listed witness has a dissection or tiling structure in its type (checked in Lean, through three levels of project definitions), although a listed theorem is about tilings. Such a declaration may state only a conclusion, an instance of part of the hypotheses, or hide the tiling inside a definition: read it and its proof before treating it as a witness.
* Building from source: a listed module imports `G3CIso2673`, whose compilation needs about 15 GB of memory.

`Erdos634.Draft.BeesonMap25b.z_t53` in `lean/Erdos634/Draft/BeesonMap25b.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  h : D.model.TwoPiThreeData α a b c
  hnc : ¬Erdos634.Draft.LaczFormal.CommAngles D.model
  t0 : D.target.angleAt (τ 0) = 2 * α
  t1 : D.target.angleAt (τ 1) = Real.pi / 3
  t2 : D.target.angleAt (τ 2) = 2 * (Real.pi / 3 - α)
conclusion:
  Erdos634.Draft.LaczFormal.Thm21.Comm a b ∧ Erdos634.Draft.LaczFormal.Thm21.Comm a c
```

### Lemma 3.5(1)

* Entry `Z-L3.5(1)`. Status: PARTIAL. Statement read: internal read recorded.
* Assumptions and limits: Records 2026-12-10: balance is counting over an abstract count function; the vertex classification, the angle totals and the corner contribution are hypotheses, not derived from a tiling. table3 matches the printed Table 3.
* Witness: `Erdos634.Draft.BeesonZ22.wit_one_center`; `Erdos634.Draft.BeesonZ22.wit_star_centers`

`Erdos634.Draft.BeesonZ22.balance` in `lean/Erdos634/Draft/BeesonZ22.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hα : 3 + ∑ t, cnt t * t.a = N
  hβ : 3 + ∑ t, cnt t * t.b = N
  hγ : ∑ t, cnt t * t.g = N
conclusion:
  ↑(cnt Erdos634.Draft.BeesonZ22.VT.center) - (↑(cnt Erdos634.Draft.BeesonZ22.VT.star) + ↑(cnt Erdos634.Draft.BeesonZ22.VT.gstar)) = 2 * ↑(cnt Erdos634.Draft.BeesonZ22.VT.dstar) + 1
```

`Erdos634.Draft.BeesonZ22.table3` in `lean/Erdos634/Draft/BeesonZ22.lean` (theorem; axioms: propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  ↑(t.a + t.b) - 2 * ↑t.g = match t with | Erdos634.Draft.BeesonZ22.VT.simple => 0 | Erdos634.Draft.BeesonZ22.VT.star => 6 | Erdos634.Draft.BeesonZ22.VT.center => -6 | Erdos634.Draft.BeesonZ22.VT.dstar => 12 | Erdos634.Draft.BeesonZ22.VT.gstar => 6 | Erdos634.Draft.BeesonZ22.VT.dsimple => 0
```

### Lemma 3.5b (contradiction step of Lemma 3.5)

* Entry `Z-L3.5b`. Status: PARTIAL. Statement read: none recorded.
* Assumptions and limits: Partial: abstract counting; the vertex classification bounds are hypotheses.
* Witness: `Erdos634.Draft.BeesonZ35.wit_hb`

`Erdos634.Draft.BeesonZ35.sum_f_zero` in `lean/Erdos634/Draft/BeesonZ35.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  ∑ v, Erdos634.Draft.BeesonZ35.f head tail v = 0
```

`Erdos634.Draft.BeesonZ35.lemma35_contra` in `lean/Erdos634/Draft/BeesonZ35.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hb : ∀ (v : V), Erdos634.Draft.BeesonZ35.bnd (cls v) ≤ Erdos634.Draft.BeesonZ35.f head tail v
  hbal : ↑{v | cls v = some Erdos634.Draft.BeesonZ22.VT.center}.card - (↑{v | cls v = some Erdos634.Draft.BeesonZ22.VT.star}.card + ↑{v | cls v = some Erdos634.Draft.BeesonZ22.VT.gstar}.card) = 2 * ↑{v | cls v = some Erdos634.Draft.BeesonZ22.VT.dstar}.card + 1
conclusion:
  False
```
