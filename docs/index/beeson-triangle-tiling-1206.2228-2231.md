# M. Beeson, arXiv:1206.2231 (Part I), 1206.2230 (Part II), 1206.2228 (Part V)

[Back to the index](../INDEX.md). How to check a row: [CHECKING.md](../CHECKING.md). All reads are internal; no outside check.

| Item | Status | Statement read | Lean declarations | Axioms | Witness | Pending (not yet approved) | Remarks |
|---|---|---|---|---|---|---|---|
| Part I, Definition 1 | DONE | internal read recorded | `Erdos634.Draft.LaczFormal.REG6BOIS.IsMaxSegment`<br>`Erdos634.Draft.LaczFormal.REG6BOIS.MaxSegment` | all standard | none recorded |  |  |
| Part I, Lemma 1<br><sub>two tiles at a flat point</sub> | PARTIAL | none recorded (the record marks it unaudited) | `Erdos634.Draft.LaczFormal.REG6BOIS.lemma1_core`<br>`Erdos634.Draft.LaczFormal.REG7L1.lemma1_dissection` | all standard | none recorded |  |  |
| Part I, Lemma 3<br><sub>degrees of roots of unity</sub> | PARTIAL | none recorded (the record marks it unaudited) | `Erdos634.Draft.LaczFormal.REG6BOIS.lemma3_degree`<br>`Erdos634.Draft.LaczFormal.REG6BOIS.totient_eq_four`<br>`Erdos634.Draft.LaczFormal.REG6BOIS.totient_eq_eight`<br>`Erdos634.Draft.LaczFormal.REG7L3.zeta_degree_four` | all standard | none recorded |  |  |
| Part I, Corollary 1 | DONE | internal read recorded | `Erdos634.Draft.LaczFormal.REG6BOIS.corollary1` | all standard | none recorded |  |  |
| Part I, Lemma 9<br><sub>equilateral tile and equilateral target</sub> | PARTIAL | none recorded (the record marks it unaudited) | `Erdos634.Draft.LaczFormal.REG6BOIS.lemma9_square` | all standard | `Erdos634.Draft.LaczFormal.REG6BOIS.lemma9_witness` |  |  |
| Part II, Lemma 20<br><sub>which angles give a cubic number</sub> | PRINT-FALSE-REPAIRED | none recorded (the record marks it unaudited) | `Erdos634.Draft.BeesonOther1206L20Corr.l20_corrected`<br>`Erdos634.Draft.BeesonOther1206L20Corr.natDegree_minpoly_cos`<br>`Erdos634.Draft.BeesonOther1206L20Corr.totient_six`<br>`Erdos634.Draft.BeesonOther1206L20Corr.l20_printed_pi7_deg6`<br>`Erdos634.Draft.BeesonOther1206L20Corr.l20_printed_pi9_deg6` | all standard | none recorded |  |  |
| Part V, Lemma 7<br><sub>a lemma on boundary edges, 120-degree tile</sub> | NOT-FORMALIZED | none recorded (the record marks it unaudited) | `Erdos634.BeesonOtherRefute12.N240.not_lemma7`<br>`Erdos634.BeesonOtherRefute12.N264.not_lemma7` | all standard | - |  | names follow the later record |
| Part V, Theorem 6<br><sub>area equations for an equilateral target</sub> | DONE-WITH-HYPOTHESIS | none recorded (the record marks it unaudited) | `Erdos634.Draft.BeesonOther1206Thm6Trig.theorem6_trig`<br>`Erdos634.Draft.BeesonOther1206Thm6Trig.tile120_sines`<br>`Erdos634.Draft.BeesonOther1206Thm6Trig.area_equations` | all standard | `Erdos634.Draft.BeesonOther1206Thm6Trig.witness_theorem6_trig` |  |  |

## Details

Given for theorems, for every entry with a restriction, and for entries with notes. "Hypotheses" are the binders of proposition type exactly as Lean prints them (white space collapsed). Data binders (the tiling, angles, numbers) are not repeated. A short list can hide strong assumptions inside a structure or a definition: read those definitions too.

### Part I, Lemma 1 (two tiles at a flat point)

* Entry `TT-I.L1`. Status: PARTIAL. Statement read: none recorded (the record marks it unaudited).
* Assumptions and limits: The printed condition 'one interior edge at P' is modelled as 'exactly two tiles have P as a vertex'; the equivalence is not proved.
* Witness: none recorded

`Erdos634.Draft.LaczFormal.REG6BOIS.lemma1_core` in `lean/Erdos634/Draft/LaczFormalREG6BOIS.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hx : 0 < x
  hxy : x ≤ y
  hyz : y ≤ z
  hsum : x + y + z = Real.pi
  ha : a = x ∨ a = y ∨ a = z
  hb : b = x ∨ b = y ∨ b = z
  hab : a + b = Real.pi
conclusion:
  a = z ∧ b = z ∧ z = Real.pi / 2
```

`Erdos634.Draft.LaczFormal.REG7L1.lemma1_dissection` in `lean/Erdos634/Draft/LaczFormalREG7L1.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hx : 0 < x
  hxy : x ≤ y
  hyz : y ≤ z
  hsum : x + y + z = Real.pi
  hcorners : ∀ (i : Fin N) (j : Fin 3), Erdos634.Geometry.cornerAngle ((D.tile i).pts (j + 1)) ((D.tile i).pts j) ((D.tile i).pts (j + 2)) ∈ {x, y, z}
  hv : v ∈ frontier D.target.carrier
  hnv : v ∉ Set.range D.target.pts
  hij : i ≠ j
  hvert : ∀ (k : Fin N), (∃ m, v = (D.tile k).pts m) ↔ k = i ∨ k = j
conclusion:
  (D.tile i).localAngle v = z ∧ (D.tile j).localAngle v = z ∧ z = Real.pi / 2
```

### Part I, Lemma 3 (degrees of roots of unity)

* Entry `TT-I.L3`. Status: PARTIAL. Statement read: none recorded (the record marks it unaudited).
* Assumptions and limits: Three arithmetic statements; records: the match of their conjunction to the printed lemma has not been re-read.
* Witness: none recorded

`Erdos634.Draft.LaczFormal.REG6BOIS.lemma3_degree` in `lean/Erdos634/Draft/LaczFormalREG6BOIS.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hn : n ≠ 0
  hco : m.Coprime n
conclusion:
  (minpoly ℚ (Complex.exp (2 * ↑Real.pi * Complex.I * (↑m / ↑n)))).natDegree = n.totient
```

`Erdos634.Draft.LaczFormal.REG6BOIS.totient_eq_four` in `lean/Erdos634/Draft/LaczFormalREG6BOIS.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hn : 0 < n
conclusion:
  n.totient = 4 ↔ n = 5 ∨ n = 8 ∨ n = 10 ∨ n = 12
```

`Erdos634.Draft.LaczFormal.REG6BOIS.totient_eq_eight` in `lean/Erdos634/Draft/LaczFormalREG6BOIS.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hn : 0 < n
conclusion:
  n.totient = 8 ↔ n = 15 ∨ n = 16 ∨ n = 20 ∨ n = 24 ∨ n = 30
```

`Erdos634.Draft.LaczFormal.REG7L3.zeta_degree_four` in `lean/Erdos634/Draft/LaczFormalREG7L3.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hc : Real.cos θ ≠ 0
  ht : Real.tan θ = ↑t
  hs : ¬∃ q, Real.sin θ = ↑q
conclusion:
  (minpoly ℚ (Complex.exp (↑θ * Complex.I))).natDegree = 4
```

### Part I, Lemma 9 (equilateral tile and equilateral target)

* Entry `TT-I.L9`. Status: PARTIAL. Statement read: none recorded (the record marks it unaudited).
* Assumptions and limits: Partial: proves only that N is a square. The statement about the type of the tiling is not formalised.
* Witness: `Erdos634.Draft.LaczFormal.REG6BOIS.lemma9_witness`

`Erdos634.Draft.LaczFormal.REG6BOIS.lemma9_square` in `lean/Erdos634/Draft/LaczFormalREG6BOIS.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hm : ∀ (i : Fin 3), D.model.oppLen i = cm
  ht : ∀ (i : Fin 3), D.target.oppLen i = ct
conclusion:
  IsSquare N
```

### Part II, Lemma 20 (which angles give a cubic number)

* Entry `TT-II.L20`. Status: PRINT-FALSE-REPAIRED. Statement read: none recorded (the record marks it unaudited).
* Assumptions and limits: The printed list is false as stated; a corrected form is proved (l20_printed_pi7_deg6 and l20_printed_pi9_deg6 give degree 6). l20_corrected is the corrected arithmetic core, with degree 3 as the condition; deriving that condition from a tiling is not part of it.
* Witness: none recorded

`Erdos634.Draft.BeesonOther1206L20Corr.l20_corrected` in `lean/Erdos634/Draft/BeesonOther1206L20Corr.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hr0 : 0 < r
  hr1 : r < 1 / 3
conclusion:
  (minpoly ℚ (2 * Real.sin (↑r * Real.pi / 2))).natDegree = 3 ↔ r = 1 / 7 ∨ r = 1 / 9
```

`Erdos634.Draft.BeesonOther1206L20Corr.natDegree_minpoly_cos` in `lean/Erdos634/Draft/BeesonOther1206L20Corr.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  h3 : 3 ≤ q.den
conclusion:
  (minpoly ℚ (Complex.exp (2 * ↑Real.pi * Complex.I * ↑q) + (Complex.exp (2 * ↑Real.pi * Complex.I * ↑q))⁻¹)).natDegree * 2 = q.den.totient
```

`Erdos634.Draft.BeesonOther1206L20Corr.totient_six` in `lean/Erdos634/Draft/BeesonOther1206L20Corr.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  h : n.totient = 6
conclusion:
  n = 7 ∨ n = 9 ∨ n = 14 ∨ n = 18
```

`Erdos634.Draft.BeesonOther1206L20Corr.l20_printed_pi7_deg6` in `lean/Erdos634/Draft/BeesonOther1206L20Corr.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  (minpoly ℚ (2 * Real.sin (↑(2 / 7) * Real.pi / 2))).natDegree = 6
```

`Erdos634.Draft.BeesonOther1206L20Corr.l20_printed_pi9_deg6` in `lean/Erdos634/Draft/BeesonOther1206L20Corr.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  (minpoly ℚ (2 * Real.sin (↑(2 / 9) * Real.pi / 2))).natDegree = 6
```

### Part V, Lemma 7 (a lemma on boundary edges, 120-degree tile)

* Entry `TT-V.L7`. Status: NOT-FORMALIZED. Statement read: none recorded (the record marks it unaudited).
* Assumptions and limits: False as stated: the two listed theorems show that the conclusion fails on two explicit tilings (N = 240 and N = 264). No corrected form is claimed.
* Witness: -
* Names: The project's status table lists other (different, weaker or abbreviated) declarations for this entry; the names given here are those of the later record.

`Erdos634.BeesonOtherRefute12.N240.not_lemma7` in `lean/Erdos634/Draft/BeesonOtherRefute12.lean` (theorem; axioms: Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  ¬Erdos634.BeesonOtherRefute12.Lemma7Concl Erdos634.BeesonOtherRefute12.N240.baseEdgeLens 42 70
```

`Erdos634.BeesonOtherRefute12.N264.not_lemma7` in `lean/Erdos634/Draft/BeesonOtherRefute12.lean` (theorem; axioms: Quot.sound, propext)

```text
hypotheses: no Prop-valued binders (read the conclusion and its definitions)
conclusion:
  ¬Erdos634.BeesonOtherRefute12.Lemma7Concl Erdos634.BeesonOtherRefute12.N264.side31 294 490
```

### Part V, Theorem 6 (area equations for an equilateral target)

* Entry `TT-V.Thm6`. Status: DONE-WITH-HYPOTHESIS. Statement read: none recorded (the record marks it unaudited).
* Assumptions and limits: The area of the triangle written three ways is a hypothesis of theorem6_trig (the triangle is not constructed as points there).
* Witness: `Erdos634.Draft.BeesonOther1206Thm6Trig.witness_theorem6_trig`

`Erdos634.Draft.BeesonOther1206Thm6Trig.theorem6_trig` in `lean/Erdos634/Draft/BeesonOther1206Thm6Trig.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hN : 0 < N
  hX : 0 < X
  hY : 0 < Y
  hZ : 0 < Z
  h : c ^ 2 = a ^ 2 + a * b + b ^ 2
  hcop : ∀ (p : ℤ), Prime p → p ∣ a → p ∣ b → p ∣ c → False
  hα0 : 0 < α
  hβ0 : 0 < β
  hαβ : α + β = Real.pi / 3
  hsa : Real.sin α = ↑a / ↑c * (√3 / 2)
  hsb : Real.sin β = ↑b / ↑c * (√3 / 2)
  hA : ↑N * (↑a * ↑b * √3 / 2) = ↑X * ↑Z * Real.sin (2 * α)
  hB : ↑N * (↑a * ↑b * √3 / 2) = ↑Z * ↑Y * Real.sin α
  hC : ↑N * (↑a * ↑b * √3 / 2) = ↑X * ↑Y * Real.sin (3 * β)
conclusion:
  ∃ k, 0 < k ∧ N = 3 * k ^ 2 * (a + 2 * b) * (a + b) ∧ X = k * c ^ 2 ∧ Y = k * c * (a + 2 * b) ∧ Z = 3 * k * b * (a + b) ∧ 264 ≤ N
```

`Erdos634.Draft.BeesonOther1206Thm6Trig.tile120_sines` in `lean/Erdos634/Draft/BeesonOther1206Thm6Trig.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  hAC : A ≠ C
  hBC : B ≠ C
  h : EuclideanGeometry.angle A C B = 2 * Real.pi / 3
conclusion:
  0 < EuclideanGeometry.angle B A C ∧ 0 < EuclideanGeometry.angle A B C ∧ EuclideanGeometry.angle B A C + EuclideanGeometry.angle A B C = Real.pi / 3 ∧ 0 < dist A B ∧ Real.sin (EuclideanGeometry.angle B A C) = dist B C / dist A B * (√3 / 2) ∧ Real.sin (EuclideanGeometry.angle A B C) = dist A C / dist A B * (√3 / 2)
```

`Erdos634.Draft.BeesonOther1206Thm6Trig.area_equations` in `lean/Erdos634/Draft/BeesonOther1206Thm6Trig.lean` (theorem; axioms: Classical.choice, Quot.sound, propext)

```text
hypotheses:
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  h : c ^ 2 = a ^ 2 + a * b + b ^ 2
  hα0 : 0 < α
  hβ0 : 0 < β
  hαβ : α + β = Real.pi / 3
  hsa : Real.sin α = a / c * (√3 / 2)
  hsb : Real.sin β = b / c * (√3 / 2)
  hA : N * (a * b * √3 / 2) = X * Z * Real.sin (2 * α)
  hB : N * (a * b * √3 / 2) = Z * Y * Real.sin α
  hC : N * (a * b * √3 / 2) = X * Y * Real.sin (3 * β)
conclusion:
  N * b * c ^ 2 = X * Z * (a + 2 * b) ∧ N * b * c = Z * Y ∧ N * c ^ 3 = 3 * X * Y * (a + b)
```
