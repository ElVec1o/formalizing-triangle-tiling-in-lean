# Printed gaps and slips found while formalizing

Version 3.0. Items 1 to 16 are those of version 1.0 and items 17 to 52 those of version 2.0, unchanged; items 53 onward are new in 3.0. Every new item is tagged **[printed issue]** (a literal statement in the print that needs repair, a missing hypothesis, a number that does not match, or a picture that closes only on part of its range) or **[our note]** (a reading choice, a hypothesis we had to make explicit, or a correction of our own earlier text; not a defect of the print). **Courtesy note, not yet sent to the authors.**

Status of every item: **as found in our formalization; not yet communicated to the authors.**
Tone: these are small observations made while turning proofs into Lean. A printed argument that a human expert
fills in without noticing is not an error in the mathematics; where we say "false" we mean the literal printed
sentence, and where the theorem itself survives we say so. Each item is based on the Lean files named, the
exact printed statement paraphrased, and what we needed instead. Our readings of the sources may be wrong;
none of this has been checked by anyone outside the project. All Lean statements are NOTE/UNAUDITED (see README).

## Laczkovich, DCG 48 (2012), "Tilings of convex polygons with congruent triangles"

1. **Lemma 7.1(i) (Cases IIIa/IIIb).** The printed counting step is false in the literal local form at
   3alpha+3beta = pi: `PrintedL71_330` and `printed_L71_330_false` (`LaczFormalBZFlaw`; 512 admissible fans, 64
   counterexamples, checked by the kernel). This was found first by Beeson and Zhang (arXiv 2604.01314, Appendix A).
   Our repair: a defect count `caseIII_defects` (stars, double stars, gamma-stars, out-degree of Gamma_a) giving
   the inequality needed by the endgame; used in `caseIIIa_repaired`, `caseIIIb_repaired`.
2. **Case IVc, boundary c-sides.** The printed "repeating the argument of IIIc" is not literal: the c-edge lies
   opposite pi/3, and a new sign lemma `Tri.flux_cedge_ivc` (file `LaczFormalIVcData`) was needed (`ivc_final_ge5`, `ivc_rat_final`). Also the
   dichotomy "no tile edge of length c on the boundary, or all of them" is proved at edge level
   (`ivc_rat_boundary_c_dichotomy`).
3. **"Every vertex on XY is normal" (Lemma 6.2/6.3 set-up).** Not assumed in the Lean proof; it is derived
   inside `excInsideAll_proved` / `gexc_start_of_corner`.
4. **Lemma 6.3, the bound at an exceptional point.** The printed bound "at most k-1" (and its justification) is
   not valid in the literal form at an exceptional point inside a tile side (a T-junction): there the end Y of
   an edge of Gamma_except can be an inner point of a step of the other division (arrival along a straight
   line). The sharp bound is k (`exc_capacity_sharp`, file `LaczFormalIIcSharp4`), which is all the argument
   needs; the conclusion of Lemma 6.3 stands.
5. **A straight vertex on the Gamma_kite cycle.** Lemma 6.2's wording "angles alpha+beta or alpha+2 gamma+beta"
   does not list a straight (pi) vertex on the cycle; we handle it explicitly in the chain argument
   (`LaczFormalIIcWN119`-`126`: nesting, convex-vertex chords).
6. **Lemma 6.2, chord and arrival cases.** The printed disjointness of chords skips the endpoint cases (a chord
   at a concave vertex ending at a concave vertex); the Gamma_except ray at a cycle vertex lies in the
   alpha+beta wedge, not between the two gamma tiles. Both are covered by the arrival-direction lemmas
   `chord_wind_ne_near`, `chord_arrival_wind_zero`, `r2c_chord_end`.
7. **Lemma 6.2, labelling.** "angles alpha, beta at V_{i-1}, V_i" is not forced: either labelling occurs
   (`spokes_angle`); we apply `ring_monotone` with swapped arguments.
8. **Section 6.1, "repeating the analogous argument of Case I".** The step hides a counting argument: Case II
   needs Lemma 4.3(iii) (hypothesis "no edge of Gamma_a starts at X or Y"), so a boundary vertex with an outgoing
   edge can block two sides. See `LaczFormalRG10CaseIIArith` and the header of the Case II files.

## Laczkovich, Discrete Math. 140 (1995), "Tilings of triangles"

9. **Theorem 5.3, case (vii) (tile with angles pi/4, pi/8).** We did not find a printed proof of this case in the
   text we used; we prove it from scratch (`lacz53_thm`: side words, law of sines, Heron area in the basis
   1, sqrt2, s, sqrt2 s). Possibly the proof is in a source we did not have; we say only that we could not
   locate it.

## Beeson, arXiv 1206.1974 (isosceles targets)

10. **Lemma 10.4.** (a) The reason "no interior segment passes through an interior star" is not justified for
    a single interior star (4,2,1), which splits as (3,1,0)+(1,1,1), both of angle pi; a straight line can
    pass through it. We replaced the claim by a weighting argument. (b) The existence of a unique outgoing
    b/c or b/a segment is shown by Figures 13-14; we formalized the relation content only (see
    `beeson_thm107_proved`, file `LaczFormalBZL7h16`) and did not formalize the figure case analysis.
11. **Lemma 10.5.** The statement says an "a or b edge on PQ" where QR is meant (typo); we add the side
    condition that an alpha corner exists, which the printed proof uses.
12. **Lemma 11.8.** Literally false at the vertex B and for the corner tiles (a tile at B has vertices on both
    AB and BC); the proof assumes E on AB, F on BC, both different from B ("E on AC" is a typo).
13. **Lemma 11.11.** "By Lemma 11.8 no tile contributes to both n and m" fails for the two tiles at B; the
    bound becomes (N+1)/4. Lemma 11.9: last step (|RP| versus |AR|). Lemma 11.13: the statement concerns the
    legs but the proof the base AC; on a leg the pigeonhole is tight (we proved the base).

## Beeson, arXiv 1206.2229 (tilings of triangles)

14. **Lemma 37.** The printed statement (a solution 0 < M < K of N + M^2 = 2K^2 for every admissible N) fails for
    N = 1 and N = 2 (kernel- and computation-checked up to K = 400); our `lemma37_pos` adds "N not a square and
    not twice a square", which matches exactly the failing cases. The descent unit matters here.
15. **Lemma 46.** "N prime implies N = +-1 mod 8" in the printed form; the argument only needs N odd (and
    0 < m < k only to exclude N = 2): `lemma46`.
## Zhang, arXiv 2512.22696

16. **Proposition 6(2), smaller-side count.** Corollary 1 for (a,b,c) = (3,5,7) uses b^2 = 25 (the larger side
    squared, 3575 = 143 * 25), whereas a literal "a > b, smaller side squared" gives (5,3,7) -> 1287. The
    printed trapezoid y = ab(a-b) is consistent with the larger-side reading only after a relabelling. We read
    it as a convention slip; Lean proves the larger-side statement in both orders (`ZhangRat7Swap`).

## New in 2.0

Same tone and the same limits as above. Each item gives what the print says, what we found, and the Lean name
that records it. For every statement that fails on a tiling, the tiling is a Lean-checked object and N is its tile
count. Items whose only support is a hand reading are marked as such. Internal audit status is given as "audited"
(a second internal reader confirmed the item) or "single internal reader".

### A. Statements that fail on an explicit tiling

17. **Beeson, TT-V (arXiv 1206.2228v2), Theorem 1** (every row of the d-matrix has a zero, for any integer-sided
    tile). In the tilings below one side of the target carries edges of all three tile lengths, so a row has no
    zero: N = 99 (side 33, edges of lengths 2, 3, 4), N = 126 (side 84), N = 240 (side 60, tile (3,5,7)),
    N = 264 (side 72), N = 77 (side 33). The printed rank argument therefore does not give the stated conclusion.
    Lean: `tt5_thm1_row_has_no_zero`, `tt5_thm1_row_has_no_zero_N99` (files `BeesonOtherRefute1` to
    `BeesonOtherRefute5`); tilings `Tiling99`, `R126Tiling`, `R240Tiling`, `R264Tiling`, `Tiling77`. Audited.
    Note: the checks are on exact integer data (edge multiplicities and length sums); the non-overlap along the
    side is not restated in the theorem. Several later statements of that paper rest on this theorem; we do not
    claim they are false.
18. **Beeson, TT-II (arXiv 1206.2230), Lemma 11** (angles (a, 2a, 2b), two tiles at the 2b corner: no tiling).
    The N = 77 tiling (tile (2,3,4)) has target angles of about 28.96, 57.91 and 93.13 degrees with exactly two
    tiles at the 93.13-degree corner. Lean: `two_tiles_at_2beta`, `k3_is_2beta`, `relation_3a_2b`
    (`BeesonOtherRefute6`), tiling `Tiling77`. Audited, at the level of cosines (injectivity of cosine on
    [0, pi] is implicit).
19. **Beeson, TT-II Theorem 1(iii) and Theorem 2 (ii), and the copy in TT-V Theorem 9(ii)** (target with angles 2a
    and b). The shape list is too short: the tilings N = 44 and N = 99 (shape (b,b,3a)), N = 189 (shape (a,a,a+2b)) and N = 77 (shape (a,2a,2b)) have targets outside it. Lean: `BeesonOtherRefute6` to `BeesonOtherRefute9`; tilings `Tiling44`, `Tiling99`, `R189Tiling`, `Tiling77`. Audited.
20. **Beeson, TT-II Corollary 2** (no non-similar tiling when N is coprime to 6). The N = 77 tiling, whose tile has
    no 120-degree angle, is a non-similar tiling with 77 coprime to 6. Lean: `coprime_to_6`, `not_similar_to_tile`
    (`BeesonOtherRefute6`). Audited for N = 77. (The N = 143 tiling bears on this corollary only if one ignores
    that Theorem 1 of the same paper excludes non-isosceles 120-degree tiles; we record that the question arises
    and do not call it a counterexample.)
21. **Beeson, TT-V Lemma 7** (no side carries both a- and b-edges for the 120-degree tile). False at N = 240 and N = 264 on the certified tilings. Lean: `N240.not_lemma7` and `N264.not_lemma7` (namespace `Erdos634.BeesonOtherRefute12`, file `BeesonOtherRefute12`; tilings `R240Tiling`, `R264Tiling`). The Lean statement is about the list of tile-edge lengths lying on one side of the target, taken from the certificate data (the bridge from the certificate to a dissection is in the tiling modules); that this list is exactly the set of edges on the side is not restated in the theorem. **Single internal reader; the match between the Lean statement and the printed Lemma 7 has not been checked by a second reader.**
22. **Beeson, TT-V Theorem 8(iv)** (N >= 479 for angles (a, 2a)). The N = 264 tiling (target (49,77,72), angles
    (a, 2a, 3b)) contradicts it if alpha is read as the larger of the two non-120-degree angles, and does not if the
    other labelling is intended; moreover Theorem 6 of the same paper allows N = 264. We record this as a question
    of reading. Lean: `t1_is_2x`, `t3_is_x`, `t2_is_pi_minus_3x` (`BeesonOtherRefute11`); tiling `R264Tiling`.
    Audited, only for the larger-angle reading.
23. **Beeson, TT-V Theorem 9(iii), Open Problem 1 and the abstract** (no tilings known for the stated class).
    Lean-checked tilings with N = 143, 240 and 264 exist; the stated bound N >= 110 and the (3,3,0) vertex
    splitting are consistent with all of them. Lean: `R143Tiling`, `R240Tiling`, `R264Tiling`. Single internal
    reader for the application to TT-V.
24. **Beeson-Zhang, Erdős 633 paper (arXiv 2604.03609), Proposition 29, Remark** ("K divides M^2" from Theorem 4
    of Beeson 1206.2229). The 63-tiling (scale 1/2, (M,K) = (3,6)) has K = 6 not dividing M^2 = 9. Lean:
    `remark29_K_dvd_fails` (`BeesonOther633D`), conditional on Beeson 1206.2229 Theorem 4 as a hypothesis;
    tiling `CevianTiling63`. Single internal reader.

### B. Printed errors confirmed by a second internal reader

25. **Beeson, TT-I (arXiv 1206.2231), Lemma 6** (N/2 a sum of two rational squares implies N even). False: N = 5,
    N/2 = (3/2)^2 + (1/2)^2. The proof's step "p^2 + q^2 divisible by 8" fails (u = 1, v = 3). Corrected form: N/2
    is such a sum iff N is. Lean: `lemma6_false`, `lemma6_corrected` (`BeesonOther1206B`). Audited.
26. **Beeson, TT-I Lemma 20 and Theorem 4** ("N is even"). Contradicted by N a square with alpha = pi/4 (right
    isosceles, N = 9); "N/2 twice a square" in Lemma 20(ii) should read "N a square"; the corrected list is N a
    square, 2k^2 or 6k^2. The same slip occurs in Beeson 1206.1974 Theorem 7.6, Case 1 (item 28). Lean:
    `lemma20_N_even_false` (`BeesonOther1206F`); the corresponding statement for 1206.1974 is `rat_branch` (`BeesonMap36d`, item 28). Audited, with a scope remark on the N = 9 case.
27. **Beeson 1206.1974 v7, Lemma 7.5(i), Case 2 / case q = 0** (AB made only of a-edges). With q = 0 arithmetic
    alone does not exclude the configuration: N = 20, p = 5, lambda = sqrt(10), a = lambda/5, b = sqrt(3/5)
    satisfies every printed equation. The hypothesis "q >= 1" is therefore genuinely extra, and the missing
    argument has to use the corner and angle structure. Lean: `q0_arith_witness` (`BeesonL74A`). Audited.
28. **Beeson 1206.1974 v7, Theorem 7.6 Case 1 (alpha = beta = pi/4).** "N = (p+r)^2/2" should be N = (p+r)^2 (N is
    a square, case (ii)); the passage through "2N a rational square, hence N even" does not match. The theorem is
    unaffected. Lean: `rat_branch` (namespace `BeesonMap36`, file `BeesonMap36d`; `BeesonMap36h` has the angle-clause variants `rat_branch_angles`, `rat_branch_alpha`). Audited.
29. **Beeson 1206.2229 v4, Lemma 22 / Theorem 3.** Lemma 22 is correct but uses implicitly that the direction
    function is defined on every edge direction, which needs Lemma 19 (all directions in the group generated by
    delta and pi), whose printed proof is not given for tiles meeting at non-edge-to-edge vertices. Lean: Lemma 22
    for any direction code with odd weights (`lemma22`, file `BeesonMap29a`). Audited.
30. **Beeson 1206.1974 v7, Lemma 7.5 proof details and Lemma 7.4 hypotheses.** The expansion of a^2 + b^2 pairs
    the coefficients wrongly and omits the rational constant y^2 + w^2 (the conclusion xy + zw = 0 is still
    correct); a step in Case 1 ("a tile at B has a b- or c-edge on AB") is unjustified and unnecessary; in Case 2
    "AB composed only of b-edges" should read AC; "X = lambda = pa + qb + r = (x+z) lambda + r" should read
    (px + qz) lambda + r; Case 1 silently needs q > 0. Lean: `l75_case1_free` (`BeesonFan3L75`), `l74_shape`
    (`BeesonFan3L74`), `l75_signs` (`BeesonMap24b`), `apex_index` and `base_index` (`BeesonFan4L75Real`), `side_corner` (`BeesonFan4Corner`). Audited.

### C. Items recorded in Lean, single internal reader

31. **Beeson 1206.1974 v7, Corollary 7.9** (N not prime follows from Theorem 7.8). Fails at N = 2: the altitude
    splits an isosceles triangle into two congruent right triangles; N = 2 is twice a square (Theorem 7.8(ii)) and
    prime. True for N > 2. Lean: `c79_prime`, `c79_two_prime` (`BeesonMap24c`).
32. **Beeson 1206.1974 v7, Lemma 4.3 (second part).** The printed list {6, 8, 12} omits n = 1, 2, 3, 4 (for
    example n = 3: cosine -1/2, sine sqrt 3/2). Lean: `wit_n3` (`BeesonMap18a`).
33. **Beeson 1206.1974 v7, Theorem 7.8 (kill of (3 pi/10, pi/5)).** The printed kill uses "alpha is an odd
    multiple of beta", which fails here (alpha = (3/2) beta, so 2 alpha = 3 beta); the hypothesis of the lemma it
    invokes does not hold. The instance is excluded by an arithmetic argument instead (a^2 rational against
    cos^2(pi/5) irrational). Lean: `instance_N_twice_square`, `instance_irr_excluded` (`BeesonL87A`).
34. **Beeson 1206.1974 v7, Lemma 11.11 and neighbours.** The printed bounds are not consistent: the statement
    gives (N-1)/4, the end of the proof N/4, and Lemma 11.12 uses a strict (N+1)/4. The counting proves only
    p <= (N+1)/4 (N odd) and p <= N/4 (N even), non-strict; 4p = N+1 is arithmetically consistent at N = 19 (no
    tiling is claimed). The printed "n + m <= N - 3" should read N - 1. Lean: `count_nm`, `leg_counts`,
    `eq_case_arith_19` (`BeesonRF24B`). The leg version of Lemma 11.13 was already item 13.
35. **Beeson 1206.1974 v7, Theorem 11.18, table.** The step rejecting q = 0 on a leg "by Lemma 11.13" uses a
    pigeonhole about the base AC, while Lemma 11.11 bounds one leg that may be the q = 0 leg; after the
    arithmetic filter a candidate remains for every N from 16 to 44. We repair the step by using both legs
    (at most one leg can have q = 0); the survivors N = 20, 28, 36, 44 coincide with the print's own survivors.
    Lean: `t1118_arith_survivors` (`BeesonRF22J`), `t1118_repaired` (`BeesonRF24A`).
36. **Beeson 1206.1974 v7, Lemma 11.9, proof.** The statement that one of the two edges supported by RP is not an
    a-edge and one is not a b-edge is argued only for edges supported by AR. We prove the lemma by a different
    route (law of cosines, six side assignments, congruences modulo k). Lean: `beeson_l11_9` (`BeesonRF22H`).
    The observation about the print is a reading, not a Lean theorem.
37. **Beeson 1206.1974 v7, Corollary 7.3.** The proof applies Lemma 7.2 to a segment on the boundary AB, while
    Definition 6.1 covers internal segments only, so that segment is not a link of the graph in question; the
    argument needs the definition extended to boundary segments and the absence of incoming links at boundary
    points. We prove the boundary versions (`no_boundary_start` and the `_b` variants). Single internal reader.
38. **Beeson 1811.09723, Lemma 12 and Lemma 13 (gamma = pi/3 part).** "c^2 = a^2 + (na)^2 - a(na) = a^2" is false
    (it equals a^2 (n^2 - n + 1); a = 1, n = 3 gives 7); the gamma = 2 pi/3 "contradiction" b^2 = 0 mod a, with
    gcd 1, only forces a = b = 1. In Lemma 13, 3(2k-1) - 6 <= N gives 6k <= N + 9, not N + 6 (k = 5, N = 21).
    Whether Lemma 12 is true is not decided. Lean: `lemma12_gamma60_printed_algebra_fails`,
    `lemma12_gamma120_arith`, `lemma13_gamma60_printed_step_fails` (`BeesonOther1811A`).
39. **Beeson 1811.09723, Lemma 12 ("exactly three tiles touch two different sides").** On the Herdt equilateral
    1440-tiling (tile (5,8,7)) six tiles have a vertex on each of two sides. Whether this contradicts the lemma
    depends on how "touch" is read, so we state it as a question. Lean: `joinCount_1440 = 6`
    (`BeesonOther1811D`). The reader judged an earlier, stronger wording overstated.
40. **Beeson 1811.09723, Table 5 and Lemma 14.** For rows N = 65, tile (9,65,61), and N = 70, tile (7,40,37),
    the printed computation solves a squared quartic and does not check the sign of the unsquared expression; the
    cells in question give negative values and the unsquared equation has no solution. Rows N = 45, 56, 60, 80, 84
    show the same artifact (no tile). In row N = 84 the tile (16,20,19) should read (16,21,19). Lean:
    `box65_empty` (`BeesonOther1811J3g`), `box70_empty` (`BeesonOther1811J3h`). Single internal reader.
41. **Beeson 1811.09723, Theorem 5 proof (Fig. 18 loops).** The loops with exclusive upper bounds force k, l >= 1
    and skip every cell with P = 0 or k = 0 or l = 0; an exhaustive exact search finds genuine algebraic solutions
    at N = 11 (tile (2,3,4), target (8,8,11)) that the printed computation does not see, so that computation does
    not by itself prove "no 11-tiling". N = 11 is excluded by a different, independent result in the project's
    spectrum list, so the theorem is not affected. Single internal reader.
42. **Beeson 1206.2229 v4, Lemma 37.** Already item 14; the descent unit is K - 2M. Lean: `lemma37_printed_repaired`
    (`BeesonMap32b`).
43. **Erdős 633 paper, Theorem 1 (scope).** Theorem 6 there (Snover-Waiveris-Williams) is false for similar tiles
    of different scale; the forward direction holds for congruent tilings, which is what Lean proves. The clause
    "2K^2 - M^2 non-square" in case (7) depends on Beeson 1206.2229 Theorem 4 and is treated as conditional.
    Lean: `thm1_forward_cong`, `thm6_bridge`, `thm5_bridge` (`BeesonOther633I`). Single internal reader.

### D. Laczkovich

44. **DM 140 (1995), Theorem 5.1 proof, residue triples.** The third residue triple (4,10,10)/24 is omitted (it is
    killed in Lean), and the other survivors are discharged only by a rectangle argument adapted in Lean to
    triangle targets; the list of a/n includes a dead 1/5, and the strict inequality 3q < 2p + r is false at four
    vectors (harmless). Lean: `LaczFormalDM140T51g`, `T51e`. Audited.
45. **DM 140, Theorem 5.1 (iii), corner count (3,0), a/n = 1/3.** At the vertex (0,3,3; v = 2) the denominator step
    divides by z - y = 0, so "n divides 18, 24, 30" is not derived for a/n = 1/3. The list in (iii) (nine values
    of beta/pi) is correct as a necessary condition; existence of tilings for beta = pi/12, pi/30, 7 pi/30 is not
    claimed. Lean: `case3_printed`, `case3_witness` (`LaczFormalDM140T51j*`). Audited.
46. **DCG 48 (2012), Theorem 2.1(v).** The theorem line reads a_k >= q^(k-1) a_1, while the existence proof on pp.
    334-335 writes a_k >= q^k a_1. Lean uses the theorem line. Single reader plus a follow-up check.
47. **DCG 48, Theorem 2.1(v) and (i): orientation of q.** The print has q = sin alpha / sin beta, while the
    hypotheses are symmetric in alpha and beta, so after relabelling the conclusion with sin beta / sin alpha is
    equally valid. Lean accepts q or 1/q with an existential choice of starting side and direction. This is why
    `theorem21_unconditional` is not labelled VERIFIED (internal): the project has not decided which encoding counts
    as "as written". Not a print error.
48. **DCG 19 (1998), Theorem 4 and Lemmas 9 to 13 (scope).** The print says "every polygon"; the Lean theorem is for
    simple polygons (the convention of the paper) and, in the true-vertex form, is stronger than the print in
    constant, class and ordered triples. The print's proof of Lemma 9 minimizes under the condition that each corner
    sum is a_i or a_i - 1, so Lemmas 10, 12, 13 are stated in that context; the displayed Lemma 9(i) is a different
    condition. Lean: `PrintedMSys`, `lemma10_print`, `lemma12_print`, `lemma13_print` (`LaczDCG19L1013A`,
    `LaczDCG19L1013B`). The bounds in Lean differ from the print's by a term n, and Lemma 13 carries 0 < n where
    the print has n >= 3.
49. **Combinatorica 10 (1990), Theorem 23, Section 5.** The printed identity in the (pi/4, pi/3, 5 pi/12)
    construction is inconsistent as displayed (a second width is negative; the displayed pieces do not sum to
    5 sqrt 2). It should presumably read P(1, 5 sqrt 2) = P(1, 4 kappa) union two T(1, s0), with
    s0 = sqrt 2 (1 - sqrt 3 / 3) and kappa = sqrt 2 (3 + sqrt 3)/6. **Hand and script reading only; no Lean
    statement; treat as a reading.**

### E. Items for which we ask rather than assert

50. **Beeson 1206.2229 v4, Table 5 of Corollary 8.** The table is the output of an unspecified computer filter; the
    printed conditions alone leave about 400 triples for N <= 108 (for example N = 2, (3,8,9), and N = 27, M = 3,
    (2,3,4)), not nine rows. We would be grateful for the exact filter. Checked by a short script; no Lean
    statement.
51. **Beeson 1206.1974 v7, Definition 6.1 (iii), (iv) and the Remark.** Read literally, clause (iii) is
    self-contradictory (a tile supported by XY has an edge on XY), and clause (iv) with "supported" meaning an
    edge inside XY is weaker than the proof of Lemma 7.2 needs; the Remark states what is used. The Lean
    definitions follow the Remark (`LinkC`, and `LinkC'` with an added pivot condition). These are reading choices,
    not errors.
52. **Beeson-Zhang, Lemma 3.5** ("no gamma angle at any vertex of ABC"). Not forced by the angle sum alone: a corner
    equal to gamma or gamma + alpha is arithmetically possible when gamma = 2 pi/3; it needs the geometric
    argument of Lemma 3.4. Lean takes the hypothesis `hγ0` and discharges it when all target angles are less
    than gamma (143-tiling) (`balance_real`, `hγ0_of_acute`, file `BeesonZ61C`). Single internal reader.

## New in 3.0

### Laczkovich, Discrete Math. 140 (1995), Sections 2 and 3 (constructions, formalized for real angles in `L95C*`)

A caution that applies to items 53 and 54: the printed pictures are small schematic drawings whose angle labels do not match the drawn angles exactly, and the text says only "similar constructions apply; see Fig. 5". A statement "the picture closes only for ..." is therefore relative to **our reading** of the picture (points, tiles, angle labels, recorded in the headers of `L95CFig5Gen`, `L95CFig7SGen`, `L95CFig7EGen`; every vertex angle sum of the reading checks). We do not claim the printed drawing is wrong; we prove that the configuration read this way has all its incidences and tiles the target iff a stated condition holds. We did not find a figure that fails on the whole admissible range.

53. **[printed issue, range] Theorem 2.4, Fig. 5 (first picture, the triangle I = (alpha, alpha+beta, alpha+beta)).** Four of the five targets of Theorem 2.4 are obtained by cutting I with cevians, so they rest on this picture. In our reading its six pieces are pairwise interior-disjoint **iff** N(a0) = a0^4 - (1 - a0^2)^3 >= 0 with a0 = 2 sin(alpha/2), i.e. alpha >= 38.2867 degrees (Lean: `L95C.F5iff.fig5_iff`; the boundary N = 0 and the case N < 0 are `L95CFig5Bound`, `L95CFig5Neg`, with the explicit failure witness `fig5_negative_witness`). For the classical tile (2,3,4) (sin(alpha/2) = 1/4, N = -23/64) the horizontal chord meets the cevian 7 2/3 units beyond the vertex, outside the figure. The theorem itself is true for all rational sin(alpha/2) in (0,1): the range N < 0 is covered by Beeson's construction (arXiv 1206.2229, Theorem 24 and Lemma 52: N(a0) has no rational root), which the project's earlier Lean (`LaczL28.thm24_all_triples`, `ratsim_iso_beeson`) uses. The printed text gives a proof only for the first triple (Fig. 4, valid for all alpha).
54. **[printed issue, range] Theorem 2.5, Fig. 7 (second picture, target (2 alpha, 2 beta, alpha+beta), and fifth picture, the equilateral target).** In our reading the pieces tile the target iff alpha >= pi/6 (second picture, exactly) and iff alpha >= beta (fifth picture; for the tile (3,5,7) with alpha opposite 3 the point M lies 125/27 times farther than the vertex). Both targets and the hypotheses of Theorem 2.5 are symmetric under alpha <-> beta, and one of alpha, beta is >= pi/6, so the theorem is true; the picture needs "alpha >= beta without loss of generality", which the figure legends do not say (Lean: `S7iff.fig7s_iff`, `E7iff.fig7e_iff`; the project's `thm25_all_triples` uses the exchange). The equilateral case also follows from Theorem 3.1.
55. **[printed issue, dependency] Theorem 2.6, fifth tile.** The fifth triple uses T = (beta', beta', 3 alpha') of Fig. 5, hence the picture of item 53 with alpha' = (pi - 2 alpha)/3; the printed argument gives it only for alpha <= 32.57 degrees. Infinitely many admissible r lie in that range, so the printed conclusion ("infinitely many isosceles T with c(T) >= 6") is unaffected. The Lean theorem `thm26` restricts to alpha < pi/12, inside the safe range; `L95C.thm26_printed` is the printed form.
56. **[printed issue, minor] Lemma 3.2.** The line "c^2 = a^2 + b^2 + ab, hence cos = -1/2" is correct only when the signed product u v = x(x+2y) y(y+2x) is negative; for u v > 0 the angle is pi/3 and c^2 = a^2 + b^2 - ab. The statement of the lemma allows both angles; the Lean statement (`Laczkovich9.lemma32_dm140`) adds "pi/3 iff the product is positive". Harmless.
57. **[our note] Theorem 3.3, the printed example.** The printed numbers (side 11 760, 2 469 600 = 2^5 3^2 5^2 7^3 triangles, tile (7,8,13) from x = -1, y = 4) are consistent: |x y (x+2y)(y+2x)| = 56, 56 * 210^2 = 2 469 600 and 11 760^2 / 56 = 2 469 600, 11 760 = 56 * 210 (`L95C.thm33_k210_numbers`). Earlier docstrings of ours misread the example (they were false and were corrected in the 2026-10-26 re-audit). `L95C.thm33_k210_not_admissible` records only that 56 does not divide 210^2, so "k = 210" must not be read as the scale parameter of the formula n = 56 k^2 where k is the side of the target in units of a tile edge; how the printed "k" is meant we did not decide. Not a printed issue.

### Beeson, Laczkovich, Zhang, "Solution of Erdős Problem 633" (arXiv 2604.03609 v3)

58. **[printed issue] Theorem 32 (2).** The second tile is printed (alpha, (2/3) beta, gamma). The proof (last lines of Theorem 32 (2)) has C = 3 beta = 2 beta' and says "pi/3 = alpha + beta = alpha + (2/3) beta'", so the second tile is (alpha, beta', gamma) with beta' = (3/2) beta, not (2/3) beta: the tiles are (A, pi/3 - A, 2 pi/3) and (A, (pi - 3A)/2, (pi + A)/2). The statement as printed is inconsistent with its own proof.
59. **[printed issue, harmless] Proposition 19 in the proof of Proposition 26.** Proposition 26 needs "b(a+b) is not a square when a^2 + b^2 + ab is"; Proposition 19 is stated for a(a+b). The hypothesis a^2 + b^2 + ab is symmetric, so the roles of a and b may be exchanged, but this is not literally the printed statement (Lean: `E19` applied to (b0, a0)).
60. **[our note] Theorem 1 (2) and (7), representation of M/K.** "legs in integer ratio M/K with M^2 + K^2 not a square" and "2 sin(A/4) = M/K with 2K^2 - M^2 not a square" do not say which representation of the ratio is meant. Squareness is invariant under scaling (M, K) by lambda (the sums scale by lambda^2), which is used implicitly; the Lean statement says "there exist M, K".
61. **[our note] Lemma 24 and Proposition 10.** Lemma 24 has no "tan theta defined" hypothesis; with the convention that tan(pi/2) is undefined the printed statement is implicitly restricted (in Lean, Mathlib's tan(pi/2) = 0 lies in the set, so the statement as printed is a theorem). In Proposition 10 the proof sets t = tan(alpha/2)/sqrt 3 while (2) says "sqrt 3 tan(alpha/2) in Q": equivalent, but formula (4), 0 < t < 1/3, refers to the proof's t.
62. **[our note, dependency] Proposition 27 and Theorem 1 (7), Proposition 29 depend on Beeson 1206.2229, Theorem 4 (N = 2K^2 - M^2); Proposition 27's proof quotes "Theorem 9 of [1]".** In Lean both are discharged without the citation: the factor is derived from the area relation (`B633NE.prop27_ns`), and the Theorem 4 relation is proved for every real dissection by `BeesonMap27c.t10_dis` through Beeson's colouring theorem (`B633NA.thm4hyp`). The chain behind `t10_dis` is internally audited with gaps only.
63. **[our note] Proposition 13, table row 5.** The text layer of the PDF reads "sqrt sin(A/4) in Q"; the page image (p. 6) shows sin(A/4) in Q (and rows 3, 6: sqrt 3 tan(A/2)). `B633NL1.Prop13Concl` uses the image. A single reading of one page image.
64. **[printed issue] Example 6.2.** The printed number N = 31 203 926 019 578 312 equals 13 442 * 1 523 606^2, where 13 442 = Area(T)/Area(S) for the Group 1 tile S (14:45:49). It cannot be the count for the Group 2 tile R (16:39:49): Area(T)/Area(R) = 15 510 and 15 510 does not divide N, so N is not 15 510 k^2 for any rational k. The text ("the first tiling") does not say which tile; the footnote should name it (`B633NL5.ex62_counts`, `ex62_not_R`).
65. **[printed issue, wording] Theorem 32 (3), "matches".** The word is used for T alone (first two columns of the table) in the printed proof but for a tiling (third and fourth column) in the statement of Proposition 13. The Lean reading is at the level of T (rows `Row1`..`Row6`) and proves "exactly one row" outside cases (1), (2) (`B633NL3`); the hypothesis "non-square" of Theorem 32 is not needed.
66. **[printed issue] Example 6.1, the numbers 3575 and 126720.** 3575 = 143 * 5^2 and 126720 = 192^2 * 55/16 are area counts at particular scales (T at scale 5, respectively 192, against the tile); the text does not state the scales. The 3575 tiling is realised in Lean (`B633NL5b.ex61_tiling_3575`); 126720 only as an area identity (`B633NL15.ex61_second_count_126720`). The minimal-n Laczkovich construction (Theorem 2.5, first triple, via Lemma 2.2 (ii), (iii)) for the tile (39,16,49) needs n >= 10 strips, hence a target scale of at least 2 * 16 n = 320 > 192; Fig. 11 is an optimised construction with no stated coordinates. The paper should state the construction or the scale.
67. **[our note] Theorem 3, alternative (2).** The hypotheses of alternative (1) are satisfiable (an isosceles triangle (0,0), (2,14), (50,0) tiled by 100 right triangles with legs 1:7, `B633NL4b.thm3_witness`). Alternative (2) (T = (2a, b, a+b), N a square) has no witness: Proposition 29 says such N exist only when 2K^2 - M^2 is a square, and no explicit instance was built.

### Beeson-Roșu, "Tiling a triangle into a prime number of congruent triangles" (arXiv 2607.23453 v3)

68. **[our note] Lemma 23 (v2 only), and the v3 changes.** The v2 statement had a typo ("x + 2z p" for "x + 2z = p"), fixed in v3; the Lean statement was unaffected. In v3 Section 11 gets the standing hypothesis "alpha is not a rational multiple of pi" (Lemma 39 and Theorem 41 carry it; both are witnessed on the real 28-tiling, `BRPFX1`), and incommensurability is cited from Theorem 2 instead of Lemma 27.
69. **[printed issue, hypothesis] Lemma 31, ordering.** The printed hypotheses (i) to (v) are the Lean hypotheses, but the Lean lemma needs the ordering a < b < c of the tile sides in addition (witnessed on the real 143-tiling, `BeesonFan9.lemma31_hyps_witness`). Whether the ordering is implied by the print's conventions we could not tell.
70. **[printed issue, hypothesis] Lemma 36.** The residual K M < K^2 - M^2 (a < b) is not derivable from the other hypotheses (counterexample (M, K) = (2, 3): a = 6 > b = 5, `BRPFX2.hkm_not_derivable`); on the real 28 tile it holds ((M, K) = (1, 2), `BRPFX2.hkm_satisfiable`). The printed lemma may need that hypothesis. By Theorem 37 the whole hypothesis set of Lemma 36 (isosceles-beta target) is hollow, so the lemma is used only inside the contradiction.
71. **[our note] Lemmas 32, 33, 34, statement changes.** (a) Lemmas 32 and 33: we added "S is a side of T" (the target lies in the half-plane 0 <= cross e (y - U)) and 1 <= n; both are implicit in the print ("We draw S horizontally ... T to the north"; a run is a sequence T1, ..., Tn). (b) Lemma 34: the end hypothesis is now stated at **both** ends of S, as printed ("an end V of S"); until 2026-10-26 our Lean assumed it at one end only, which made our statement **stronger** than the print (found by the full-read audit and fixed; `BRPFW4Def.PrintedL34`, `BRPFW4L34e1`..`e6`). (c) Section 11's standing assumptions as hypotheses: tile (km, k^2 - m^2, k^2), gcd(m, k) = 1, 1 <= m < k, alpha/pi irrational, no tile has gamma at a vertex of T. `1 <= m`, `m < k` and irrationality are redundant (`hasSides_range`, `alphaT_irr`); gcd(m, k) = 1 and "no gamma at a vertex of T" are needed (controls `coprime_control_99`, `nogamma_control_twD`). Open questions Q-S7-1 to Q-S7-5 (interior lines, "no gamma" beyond the two ends, r = 0 with s <= n, the mirror reading, the five-tile vertex) are in `COVERAGE_V3_UPDATE.md`, section 5.
72. **[our note, open question] Theorem 9, "incommensurable".** The printed hypothesis (p. 1) is that the tile's angles are incommensurable (no angle a rational multiple of pi). That does not literally cover a tile with one rational and two irrational angles (for example a right triangle with irrational alpha) tiling a non-isosceles triangle. Lean's `W1L3.w1_thm9` assumes only that some model angle is irrational and its case chain is exhaustive. Is the mixed case covered elsewhere in the paper (Theorem 4, Corollary 8), or is it a gap in the printed statement? We do not know.
73. **[our note] What the "own route" is not.** See the wording note in `COVERAGE_V3_UPDATE.md`: the Lean proof of Theorem 42 that avoids three project theorems is not a formalization of the printed proof; only Theorems 37 and 41 (leaves iso6, iso7, g1b) are formalized along the printed route, and the hypotheses of its contradiction steps are unsatisfiable by Theorem 37.

## Credit
Laczkovich, Beeson, Beeson-Roșu, Beeson-Zhang (2604.01314, 2604.03609), Zhang, Snover-Waiveris-Williams. Beeson and
Zhang found item 1 before us. The 1440- and 1944-tilings used as controls are Herdt's; Paliy's tilings and ledgers
were used as comparisons.
