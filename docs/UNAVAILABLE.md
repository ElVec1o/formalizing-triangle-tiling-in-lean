# Entries that are not marked DONE

Generated from `docs/index.tsv`: every entry of the index whose recorded status is not DONE, grouped by status. The status is the project's own record (see `INDEX.md`); all reads behind it are internal, and nobody outside the project has checked them. The reason is the entry's note in the index (its summary of assumptions and limits; where there is none, its witness note; where there is neither, a fixed sentence for the status). Details, declarations and witnesses: the per-paper pages in `index/`.

| Status | Entries |
|---|---|
| NOT-FORMALIZED | 6 |
| OPEN-MATH | 2 |
| PARTIAL | 38 |
| DONE-WITH-HYPOTHESIS | 35 |
| PRINT-FALSE-REPAIRED | 5 |
| NOT-APPLICABLE | 25 |
| **Total** | 111 |

## Not formalized (NOT-FORMALIZED, 6)

| Paper | Item | Entry | Description | Reason |
|---|---|---|---|---|
| Laczkovich, DCG 48 (2012) | Lemma 3.5 | `A-Lem3.5` | - | No Lean statement. Records: needs a degree fact on cos(pi/N) that was not formalised. |
| Laczkovich, DCG 48 (2012) | Theorem 3.4(iii) | `A-Thm3.4(iii)` | - | No Lean statement. Records: the paper cites a work that was not available. |
| Beeson, arXiv:1206.2229 | Corollary 8 | `T-C8` | - | No Lean statement. Records: the printed corollary depends on a computer filter that the paper does not specify. |
| Beeson, arXiv:1206.2229 | Corollary 9 | `T-C9` | - | Records 2026-12-10: no Lean statement of the printed Corollary 9 (base angles alpha, N = L^2 + c^2 N1) was located. The listed tc9_if proves the shape of Corollary 5 (apex alpha) and is kept as an auxiliary declaration. |
| Beeson, arXiv:1206.2229 | Theorem 2 | `T-T2` | a graph-theoretic exclusion theorem | Not formalised as printed. beeson_thm2_skeleton is an abstract graph argument whose two geometric obligations are hypotheses. |
| Beeson, arXiv:1206.2228/2230/2231 | Part V, Lemma 7 | `TT-V.L7` | a lemma on boundary edges, 120-degree tile | False as stated: the two listed theorems show that the conclusion fails on two explicit tilings (N = 240 and N = 264). No corrected form is claimed. |

## Open questions (OPEN-MATH, 2)

| Paper | Item | Entry | Description | Reason |
|---|---|---|---|---|
| project statements (polygons with a 2π/3 tile) | L7-CaseE | `L7-CaseE` | - | No Lean statement: open question. |
| project statements (polygons with a 2π/3 tile) | L7-NONREG | `L7-NONREG` | - | No Lean statement: open question. |

## Partly formalized (PARTIAL, 38)

| Paper | Item | Entry | Description | Reason |
|---|---|---|---|---|
| Beeson, arXiv:1811.09723 | Lemma 12 | `1811.L12` | number of join tiles | Partial and reading-dependent: counting bounds from stated incidence hypotheses. Records: no refutation of the printed lemma is claimed. |
| Laczkovich, DCG 48 (2012) | Lemma 4.2 | `A-Lem4.2` | local graph lemma | Needs a non-empty graph edge (GaEdge) and a normal head together with non-commensurability (NotComb); no instance of the full set in the printed setting is known to the records. |
| Laczkovich, DCG 48 (2012) | Lemma 4.5 | `A-Lem4.5` | local block lemma | Assumes a local configuration (Lemma45Block) in a regular tiling; no instance in the convex setting is known to the records. |
| Laczkovich, DCG 48 (2012) | Lemma 7.2 | `A-Lem7.2` | the invariant on small polygons | Assumes alpha not a rational multiple of pi. Records: the case N = 4 is proved in a repaired form; the other cases match. |
| Laczkovich, DCG 48 (2012) | Lemma 8.1 | `A-Lem8.1` | graph lemma, gamma = pi/3 | Hypotheses: regular tiling, equal counts, gamma = pi/3, NotComb. Limitation is in the witness, not the statement. |
| Laczkovich, DCG 48 (2012) | Lemma 9.1 | `A-Lem9.1` | graph lemma, gamma = pi/2 | Hypotheses: regular tiling, equal counts, gamma = pi/2, NotComb. Limitation is in the witness, not the statement. |
| Laczkovich, DCG 19 (1998) | Lemma 12 | `DCG19-Lem12` | a denominator bound (large-N case) | Assumes a minimal system with more than 8n+16 pieces and a pair of rows with a covering property; these large-N hypotheses have no instance. |
| Laczkovich, DCG 19 (1998) | Lemma 13 | `DCG19-Lem13` | a second denominator bound (large-N case) | Assumes a minimal system with more than 120n pieces; no instance is known. |
| Laczkovich, DCG 19 (1998) | Theorem 2 | `DCG19-Thm2` | regular polygons tiled by similar triangles | Partial: the status column covers a range of n only. Each listed theorem proves the statement Thm2Stmt for one n. For n of 19 or more the construction used here was not reproduced; nothing is claimed against the paper. |
| Beeson, arXiv:1206.1974 | Corollary 7.3 | `I-C7.3` | corollary on the base side | Only the branch with the angle model.angleAt 2 an irrational multiple of pi (IrrPi), right angle at model vertex 1, and under NoRelation. Records: the rational branch is not covered. |
| Beeson, arXiv:1206.1974 | Lemma 10.1 | `I-L10.1` | - | Records 2026-12-10: arithmetic for angle-count sums equal to pi (points inside a side). No dissection in the statement; the corners of ABC are not covered. |
| Beeson, arXiv:1206.1974 | Lemma 10.4 | `I-L10.4` | essential segments | Partial: a relation among the side lengths is derived for a maximal segment only when its two one-sided count vectors differ (the hypothesis of essential_segment_relation). Records: selecting such segments from the graphs of the paper is not formalised. |
| Beeson, arXiv:1206.1974 | Lemma 10.6 | `I-L10.6` | segment with a relation for the longest side | Partial: gives only the three-way alternative of relations for a segment with unequal count vectors. Records: that the segment comes from the relevant graph, and the boundary clauses, are not proved here. |
| Beeson, arXiv:1206.1974 | Lemma 11.11 | `I-L11.11` | bound on tiles along a leg | Partial: counting statements about abstract sets of tile indices. The geometric facts used (overlap of the two sets at most 2, and others) are hypotheses. The bounds obtained are weaker than the printed ones. Records: for one value N=19 the printed bound does not follow from this counting. |
| Beeson, arXiv:1206.1974 | Lemma 11.13 | `I-L11.13` | boundary decomposition of a side | Partial: a longest-side edge on every side; a middle-side edge only on a side with an alpha angle at both ends. Records: the printed argument was followed only for the base. |
| Beeson, arXiv:1206.1974 | Lemma 11.15 | `I-L11.15` | decidability | Partial: only correctness of a bounded search for the arithmetic boundary data. Decidability of the existence of a tiling is not formalised. |
| Beeson, arXiv:1206.1974 | Lemma 12.2 | `I-L12.2` | segment lemma for the 2 pi/3 tile | Partial: proved for an abstract fan of tiles at a vertex with the stated end conditions; the passage from the printed segment definition is not done. |
| Beeson, arXiv:1206.1974 | Lemma 7.1 | `I-L7.1` | first graph lemma, right tile | Assumes a link of the project's LinkC (or LinkUse) form, and, unless the two acute angles are equal, the condition L71Hyp on those angles. Records: the Lean link definition is not word for word the printed definition. |
| Beeson, arXiv:1206.1974 | Lemma 7.2 | `I-L7.2` | continuation of Lemma 7.1 (degrees in the graph) | Not the whole lemma. The degree statements are for an abstract directed graph with in-degree at most 1 and a successor at every head. The geometric steps assume NoRelation and further local data (a wall segment, interior point, no straddling, left-maximality) that are not derived. Records: boundary case, starting link and termination are open. |
| Beeson, arXiv:1206.1974 | Theorem 2.1 | `I-T2.1` | - | Records 2026-12-10: only the 30-60-90 fragment (tile 30-60-90 and target similar gives N a square or 3m^2). The statement "N not a square forces right triangles", the dichotomy (i)/(ii) and its exclusivity are not stated. |
| Beeson, arXiv:1206.1974 | Theorem 8.1 | `I-T8.1` | table of rational angle cases | not extracted: the record cites no Lean declaration for this row (it refers to a table of the paper). |
| project statements (polygons with a 2π/3 tile) | L7-CaseO | `L7-CaseO` | a project statement, not from any paper | Assumes alpha irrational, TwoPiThreeData, no gamma angle at a corner, and a, c incommensurable. Records: it is open whether these can hold together. |
| Beeson and Roșu, arXiv:2607.23453 | Lemma 11 | `R-L11` | - | Records 2026-12-10: the Lean statement gives cos alpha and sin alpha but not the printed sin 2alpha and sin 3alpha. |
| Beeson and Roșu, arXiv:2607.23453 | Lemma 27 | `R-L27` | - | Records 2026-12-10: lemma27_h1 is a Niven-type core given cos alpha = (b+c)/(2c) and 0 < b < c; the link to the tile (Lemma 25) is not stated and the beta/pi half is not stated. |
| Beeson, arXiv:1206.2229 | Lemma 16 | `T-L16` | end of a reverse arrow | Partial: assumes NoRelation, the tail data of the arrow, and that no internal segment passes through the end point (used in the paper without a separate proof). Records: part of the final case is not formalised. |
| Beeson, arXiv:1206.2229 | Lemma 25 | `T-L25` | boundary formula | Partial: the per-tile identity from Lemma 21 is the explicit hypothesis of lemma25_maxseg. |
| Beeson, arXiv:1206.2229 | Lemma 55 | `T-L55` | congruence conditions, one isosceles shape | Partial: only the arithmetic divisibility steps; the gluing construction and the colouring step are not formalised. |
| Beeson, arXiv:1206.2229 | Theorem 18 | `T-T18` | tiling equation, one isosceles shape | Partial: a repaired arithmetic statement (no prime N under the listed equations and one inequality). Records: one step of the printed proof does not go through as written; the Lean statement is a repaired form, not the printed statement. |
| Beeson, arXiv:1206.2228/2230/2231 | Part I, Lemma 1 | `TT-I.L1` | two tiles at a flat point | The printed condition 'one interior edge at P' is modelled as 'exactly two tiles have P as a vertex'; the equivalence is not proved. |
| Beeson, arXiv:1206.2228/2230/2231 | Part I, Lemma 3 | `TT-I.L3` | degrees of roots of unity | Three arithmetic statements; records: the match of their conjunction to the printed lemma has not been re-read. |
| Beeson, arXiv:1206.2228/2230/2231 | Part I, Lemma 9 | `TT-I.L9` | equilateral tile and equilateral target | Partial: proves only that N is a square. The statement about the type of the tiling is not formalised. |
| Beeson and Zhang, arXiv:2604.01314 | Lemma 3.1 | `Z-L3.1` | parity at a flat vertex | Partial: the parity step in an abstract fan, and real-dissection forms at interior and boundary points under the stated local edge data (alpha irrational). The extension to a maximal segment as printed is not complete. |
| Beeson and Zhang, arXiv:2604.01314 | Lemma 3.2 | `Z-L3.2` | parity at a simple vertex | Partial: abstract fan model only. |
| Beeson and Zhang, arXiv:2604.01314 | Lemma 3.5(1) | `Z-L3.5(1)` | - | Records 2026-12-10: balance is counting over an abstract count function; the vertex classification, the angle totals and the corner contribution are hypotheses, not derived from a tiling. table3 matches the printed Table 3. |
| Beeson and Zhang, arXiv:2604.01314 | Lemma 3.5b | `Z-L3.5b` | contradiction step of Lemma 3.5 | Partial: abstract counting; the vertex classification bounds are hypotheses. |
| Beeson and Zhang, arXiv:2604.01314 | Lemma 4.1 | `Z-L4.1` | pairing of internal longest edges | Partial: for an abstract family of supported edges satisfying the side-length balance on each segment; that a tiling supplies such a family is a hypothesis. |
| Beeson and Zhang, arXiv:2604.01314 | Lemma 4.2 | `Z-L4.2` | form of segment directions | Partial: for the inductively defined set Reach of directions; that every tiling segment lies in it is not proved here. |
| Beeson and Zhang, arXiv:2604.01314 | Lemma 5.1 | `Z-L5.1` | parallelograms and kites carry zero invariant | Partial: the cancellation for one glued pair of tile orientations. |

## Formalized with an extra hypothesis or in a narrower form (DONE-WITH-HYPOTHESIS, 35)

| Paper | Item | Entry | Description | Reason |
|---|---|---|---|---|
| auxiliary library statements | B-L12-edges | `B-L12-edges` | edge count equals tile count at a vertex | Covers interior vertices and boundary non-corner vertices; corner vertices and the parity of paths are not included. |
| auxiliary library statements | T-SEG | `T-SEG` | walking along an interior segment | One side of the segment per application; assumes no tile interior meets the open segment. Records: the ordered list is not constructed. |
| Beeson, Laczkovich and Zhang, arXiv:2604.03609 | Thm 32 | `E633-Thm_32` | uniqueness and existence of tile angles | Split into several theorems (uniqueness, two existence families, a three-row classification); each has the hypotheses shown. Records: one hypothesis could still be derived inside the proof. |
| Beeson, arXiv:1206.1974 | Lemma 10.2 | `I-L10.2` | vertex counting identity | Assumes gamma = 2 alpha, alpha not a rational multiple of pi, and the three target angles alpha, alpha, alpha+beta. l10_2_count is the abstract counting form. |
| Beeson, arXiv:1206.1974 | Lemma 10.5 | `I-L10.5` | boundary vertex lemma | Stated for tile angles with angle 1 = pi - 3 alpha and angle 2 = 2 alpha, alpha irrational; assumes a local fan at the vertex and the two boundary conditions on the first and last tile. |
| Beeson, arXiv:1206.1974 | Lemma 11.1 | `I-L11.1` | side relation for the (alpha, beta, 2 alpha) tile | Assumes alpha irrational, TwoAlphaData for the model, and both base angles of the target equal to alpha. |
| Beeson, arXiv:1206.1974 | Lemma 11.10 | `I-L11.10` | number of tiles on the base | Assumes alpha irrational, TwoAlphaData, base angles alpha; existential in the polygon labelling (see the type). Records: one case of the printed proof is argued differently; the variant with the 2 pi/3 tile is not done. |
| Beeson, arXiv:1206.1974 | Lemma 11.12 | `I-L11.12` | size bounds on the tile sides | Arithmetic statement; assumes 4(p+q+r) < N+1 (the content of Lemma 11.11, not proved geometrically) and the two side/area equations. |
| Beeson, arXiv:1206.1974 | Lemma 11.14 | `I-L11.14` | finitely many candidate tiles for given N | The finite set is defined arithmetically; that a tiling lands in it assumes the conditions of Lemmas 11.2, 11.11 (and 11.13 in the sharper version) as explicit hypotheses that are not derived from a tiling. |
| Beeson, arXiv:1206.1974 | Lemma 11.17 | `I-L11.17` | boundary tiling lemma | Assumes alpha irrational, TwoAlphaData, base angles alpha; the printed wording is formalised as the exclusion of one configuration of side walks. Records: four steps of the printed proof are argued differently; depends on the formalised rationality theorem (Theorem 10.7). |
| Beeson, arXiv:1206.1974 | Lemma 11.4 | `I-L11.4` | area equation | Same hypotheses as I-L11.1 (one theorem covers both). |
| Beeson, arXiv:1206.1974 | Lemma 11.5 | `I-L11.5` | second area equation | Assumes alpha irrational, TwoAlphaData, both base angles alpha. |
| Beeson, arXiv:1206.1974 | Lemma 11.6 | `I-L11.6` | - | Records 2026-12-10: assumes that N b is a square, which the paper derives from the tiling; the tiling, isosceles and irrationality hypotheses are absent (arithmetic core). |
| Beeson, arXiv:1206.1974 | Lemma 11.8 | `I-L11.8` | no tile edge across between two sides | Assumes alpha irrational, TwoAlphaData, base angles alpha, and a tile with one vertex inside each of the two named sides. Records: read literally, the printed statement fails at one corner, and one proof step is argued differently. |
| Beeson, arXiv:1206.1974 | Lemma 11.9 | `I-L11.9` | tile on the base away from the corners | Assumes alpha irrational, TwoAlphaData, base angles alpha; the conclusion is stated through a polygon presentation of the target (see the type). Records: a different proof is used, because one step of the printed argument was not reproduced. |
| Beeson, arXiv:1206.1974 | Lemma 12.9 | `I-L12.9` | side formulae, 2 pi/3 isosceles case | Assumes the target side lengths X, Y are integers in tile units and the tile sides are coprime integers; the geometric form also takes the cosine rule and two area identities as hypotheses. |
| Beeson, arXiv:1206.1974 | Theorem 12.12 | `I-T12.12` | finite candidate list for given N | Completeness assumes the target sides are integer multiples X, Y of the tile unit; the other half holds by construction of the list. |
| Beeson, arXiv:1206.1974 | Theorem 12.5 | `I-T12.5` | the 2 pi/3 tile has rational side ratios | Assumes alpha irrational, TwoPiThreeData, both base angles alpha. Conclusion: side lengths pairwise commensurable. |
| Beeson and Roșu, arXiv:2607.23453 | Lemma 17 | `R-L17` | - | Records 2026-12-10: assumes X, Y, Z are natural numbers; the paper derives integrality from a tiling by an integer tile. No dissection in the statement. |
| Beeson and Roșu, arXiv:2607.23453 | Lemma 31 | `R-L31` | two longest-side edges on a side, obtuse tile | Assumes beyond the core statement: NotSingleEdge and Hyp4, no obtuse tile angle at the two end corners, alpha not a rational multiple of beta, and an ordering of the model sides. |
| Beeson and Roșu, arXiv:2607.23453 | Lemma 36 | `R-L36` | no middle-side edge on the sides | Assumes the extra inequality km < k^2 - m^2 (the order of two tile sides), among the listed hypotheses. |
| Beeson, arXiv:1206.2229 | Corollary 3 | `T-C3` | - | Records 2026-12-10: the Lean statement is the final arithmetic step only. It assumes n = kt (Lemma 37) and n < jk (Lemma 34), whose own entries carry extra hypotheses; n is not tied to the b edges on side AC. |
| Beeson, arXiv:1206.2229 | Corollary 4 | `T-C4` | shape determines the tile | Algebraic identity only; the geometric input is a hypothesis. |
| Beeson, arXiv:1206.2229 | Lemma 21 | `T-L21` | signs of two direction invariants on tile edges | Takes a direction code as data (hypothesis on its two functions) and proves the sign pattern in a form that is not word for word the printed one. |
| Beeson, arXiv:1206.2229 | Lemma 23 | `T-L23` | values of the invariants at the target sides | Stated for the direction code with a fixed base side; assumes the angle congruences at the other two corners. |
| Beeson, arXiv:1206.2229 | Lemma 28 | `T-L28` | the quadratic parameter kappa | Algebraic identities for the five cases, each from the corresponding row of Theorem 4 given as a hypothesis. |
| Beeson, arXiv:1206.2229 | Lemma 30 | `T-L30` | tile vertices lie on a lattice | Assumes the tile is scalene (to derive the congruence condition). The combined one-line statement is not written; apply lemma30_lattice with cong_of_congruent and sep_of_congruent. |
| Beeson, arXiv:1206.2229 | Lemma 34 | `T-L34` | a bound on one edge count | Only the arithmetic inequality: assumes 0<b, 0<f, 0<c and the side equation. The geometric facts that give f>0 are not proved. |
| Beeson, arXiv:1206.2229 | Lemma 37 | `T-L37` | divisibility of matrix entries | Arithmetic statement; the side decompositions of the target are hypotheses. |
| Beeson, arXiv:1206.2229 | Lemma 38 | `T-L38` | side decomposition, one isosceles shape | Assumes NotSingleEdge, a non-divisibility condition on the sides, the ordering a<b<c of the model sides and stated target corner angles. |
| Beeson, arXiv:1206.2229 | Lemma 54 | `T-L54` | relation between two scale parameters | Algebraic identity only; the side formulae are hypotheses. Records: the numbering differs by one from the paper. |
| Beeson, arXiv:1206.2229 | Lemma 8 | `T-L8` | side with two longest-side edges, obtuse tile | Assumes beyond the printed lemma: NotSingleEdge (a condition printed in another lemma, not in this one), Hyp4, the ordering of the two shorter model sides, and alpha not a rational multiple of beta. |
| Beeson, arXiv:1206.2229 | Theorem 17 | `T-T17` | algorithm for the second tiling equation | Two separate halves: a geometric theorem producing the equation (see its hypotheses) and a finite arithmetic search set shown sound and complete. They are not joined into one statement. |
| Beeson, arXiv:1206.2229 | Theorem 19 | `T-T19` | second form of the tiling equation | Takes the tiling equation N(m+k)^2 = M^2(3k^2-m^2) as a hypothesis. |
| Beeson, arXiv:1206.2228/2230/2231 | Part V, Theorem 6 | `TT-V.Thm6` | area equations for an equilateral target | The area of the triangle written three ways is a hypothesis of theorem6_trig (the triangle is not constructed as points there). |

## False as printed; a corrected form is proved (PRINT-FALSE-REPAIRED, 5)

| Paper | Item | Entry | Description | Reason |
|---|---|---|---|---|
| Beeson, arXiv:1811.09723 | Lemma 13 | `1811.L13` | a counting bound | The printed bound does not follow from the stated counting argument; lemma13_general is the corrected counting statement under explicit hypotheses, and lemma13_witness_sharp shows its constant is attained. |
| Laczkovich, DCG 48 (2012) | Lemma 7.1 | `A-Lem7.1` | out-degree and in-degree | Clause (i) is false as stated in one case (printed_L71_330_false; the counterexample is due to Beeson and Zhang). caseIIIa_repaired proves, by a different route, the conclusion needed in that case, for a regular tiling with gamma = 2 pi/3 and NotComb. |
| Laczkovich, DCG 48 (2012) | Theorem 2.1 (main) | `A-Thm2.1 (main)` | classification of convex polygons with regular tilings, nine cases | theorem21_unconditional assumes only a regular tiling, but in clause (v) it allows either ratio sin(alpha)/sin(beta) or its inverse. With the labels of alpha and beta fixed the printed wording of (v) is false as stated; the corrected form, allowing alpha and beta to be interchanged, is theorem21_unconditional_printed_v. 'Regular' is read with labelled angles. The recorded status rests on a hand argument together with a Lean existence theorem (a later Lean proof of the falsity is listed as pending). Context: the paper'''s own proof of Lemma 6.3, the step that produces (v), interchanges alpha and beta by symmetry, so the corrected form is plausibly what was meant. |
| Beeson, arXiv:1206.1974 | Lemma 4.4 | `I-L4.4` | Pythagorean triples | The printed parametrisation is false as stated (it omits a common factor and the swap of the two legs; lemma44_printed_false is the instance 6, 8, 10). lemma44_classification is the corrected form with both. lemma44_primitive assumes gcd(x,y)=1, x odd, z>0. |
| Beeson, arXiv:1206.2228/2230/2231 | Part II, Lemma 20 | `TT-II.L20` | which angles give a cubic number | The printed list is false as stated; a corrected form is proved (l20_printed_pi7_deg6 and l20_printed_pi9_deg6 give degree 6). l20_corrected is the corrected arithmetic core, with degree 3 as the condition; deriving that condition from a tiling is not part of it. |

## Auxiliary entries (NOT-APPLICABLE, 25)

| Paper | Item | Entry | Description | Reason |
|---|---|---|---|---|
| Beeson, Laczkovich and Zhang, arXiv:2604.03609 | Example 6.1 | `E633-Example_6.1` | - | Auxiliary entry: a definition, a library step or a companion entry; no further note recorded. |
| Beeson, Laczkovich and Zhang, arXiv:2604.03609 | Example 6.2 | `E633-Example_6.2` | - | Auxiliary entry: a definition, a library step or a companion entry; no further note recorded. |
| Beeson, Laczkovich and Zhang, arXiv:2604.03609 | Problem 633 statement | `E633-Problem_633_statement` | - | Auxiliary entry: a definition, a library step or a companion entry; no further note recorded. |
| Beeson, arXiv:1206.1974 | Definition 6.1 | `I-D6.1` | - | Auxiliary entry: a definition, a library step or a companion entry; no further note recorded. |
| Beeson, arXiv:1206.1974 | Definition 6.1iv | `I-D6.1iv` | - | Auxiliary entry: a definition, a library step or a companion entry; no further note recorded. |
| Beeson, arXiv:1206.1974 | Definition 6.1print | `I-D6.1print` | - | Auxiliary entry: a definition, a library step or a companion entry; no further note recorded. |
| Beeson, arXiv:1206.1974 | Lemma 7.1c | `I-L7.1c` | - | Auxiliary entry: a definition, a library step or a companion entry; no further note recorded. |
| Beeson, arXiv:1206.1974 | Lemma 7.2a | `I-L7.2a` | - | Auxiliary entry: a definition, a library step or a companion entry; no further note recorded. |
| Beeson, arXiv:1206.1974 | Lemma 7.2b | `I-L7.2b` | - | Auxiliary entry: a definition, a library step or a companion entry; no further note recorded. |
| Beeson, arXiv:1206.1974 | Lemma 7.2c | `I-L7.2c` | - | Auxiliary entry: a definition, a library step or a companion entry; no further note recorded. |
| Beeson, arXiv:1206.1974 | Lemma 7.2in | `I-L7.2in` | - | Auxiliary entry: a definition, a library step or a companion entry; no further note recorded. |
| Beeson, arXiv:1206.1974 | Lemma 7.2tail | `I-L7.2tail` | - | Auxiliary entry: a definition, a library step or a companion entry; no further note recorded. |
| Beeson, arXiv:1206.1974 | Lemma 7.2wall | `I-L7.2wall` | - | Auxiliary entry: a definition, a library step or a companion entry; no further note recorded. |
| Beeson, arXiv:1206.1974 | Lemma 7.5NR | `I-L7.5NR` | - | Auxiliary entry: a definition, a library step or a companion entry; no further note recorded. |
| Beeson, arXiv:1206.1974 | Theorem 7.10(i) | `I-T7.10(i)` | - | Auxiliary entry: a definition, a library step or a companion entry; no further note recorded. |
| Beeson, arXiv:1206.1974 | Theorem 7.10(ii-if) | `I-T7.10(ii-if)` | - | Auxiliary entry: a definition, a library step or a companion entry; no further note recorded. |
| Beeson, arXiv:1206.1974 | Theorem 7.10(iii) | `I-T7.10(iii)` | - | Auxiliary entry: a definition, a library step or a companion entry; no further note recorded. |
| Beeson, arXiv:1206.1974 | Theorem 7.10(iv) | `I-T7.10(iv)` | - | Auxiliary entry: a definition, a library step or a companion entry; no further note recorded. |
| Beeson, arXiv:1206.1974 | Theorem 7.10(v) | `I-T7.10(v)` | - | Auxiliary entry: a definition, a library step or a companion entry; no further note recorded. |
| project statements (polygons with a 2π/3 tile) | L7-hexagon | `L7-hexagon` | - | Auxiliary entry: a definition, a library step or a companion entry; no further note recorded. |
| project statements (polygons with a 2π/3 tile) | L7-trichotomy | `L7-trichotomy` | - | Auxiliary entry: a definition, a library step or a companion entry; no further note recorded. |
| Beeson and Roșu, arXiv:2607.23453 | Lemma 31 (companion entry: witness declarations) | `R-L31-wit` | - | Auxiliary entry: a definition, a library step or a companion entry; no further note recorded. |
| Beeson and Roșu, arXiv:2607.23453 | Lemma 36 (companion entry: witness declarations) | `R-L36-wit` | - | Auxiliary entry: a definition, a library step or a companion entry; no further note recorded. |
| Beeson, arXiv:1206.2229 | Lemma 38 (companion entry: witness declarations) | `T-L38-wit` | - | Auxiliary entry: a definition, a library step or a companion entry; no further note recorded. |
| Beeson, arXiv:1206.2229 | Lemma 8 (companion entry: witness declarations) | `T-L8-wit` | - | Auxiliary entry: a definition, a library step or a companion entry; no further note recorded. |
