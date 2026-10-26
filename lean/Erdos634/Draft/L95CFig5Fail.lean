import Erdos634.Draft.L95CChart
import Erdos634.Draft.LaczFormalL28T4
import Erdos634.Draft.LaczFormalL26Beeson

/-!
# L95C Fig5Fail: the first picture of Laczkovich's Fig. 5 closes iff `N(a0) >= 0` (Stage B1, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Thm 2.4, Fig. 5), Beeson (arXiv 1206.2229, Thm 23/24, Lemma 52),
Beeson-Zhang, Zhang, Roșu, Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.

## The reading of the printed picture (EXACTLY what is formalized; the printed drawing is schematic)

Tile `(a, b, c)` = sides opposite `(alpha, beta, gamma)`, with `3 alpha + 2 beta = pi`, `gamma = 2 alpha + beta`, `a = a0 c`,
`b = (1 - a0^2) c`, `a0 = 2 sin(alpha/2)` (the relation `b c = c^2 - a^2` of Beeson's Lemma 52), `0 < a0 < 1`.
Target: the isosceles triangle `I = P BL BR` with angles `(alpha, alpha+beta, alpha+beta)` (apex `P`), used for four of the five
targets of Thm 2.4 ("Similar constructions apply for the other triples; see Fig. 5").  Points:

* `O` an interior point with four angles `gamma, gamma, gamma, beta` around it; rays from `O` in this order:
  `R1` (angle 0), `L1` (`gamma`), `BL` (`2 gamma`), `R2` (`3 gamma = 2 pi - beta`), and `M` on the ray `O -> BL`.
* the six pieces: tiles `P L1 R1`, `L1 O R1`, `L1 O BL`, `O R1 R2`, `O M R2`, and the Lemma 2.2(ii) trapezoid `BL M R2 BR`
  (angles `alpha, beta+gamma, gamma, alpha+beta`), where `M R2` is parallel to the base `BL BR`, `P, L1, BL` are collinear (left side
  of `I`), `P, R1, R2, BR` are collinear (right side of `I`).
* Sizes: every tile shares a full side with its neighbour, so they are forced (see `fig5_tiles`): `|O L1| = a`, `|O R1| = b`,
  `|O BL| = a^2/b` (`= |OL1| sin(alpha)/sin(beta)`), `|O R2| = b c/a` (`= |OR1| sin(gamma)/sin(alpha)` times the scale), `|O M| = b^2 c/a^2`
  (`= |OR2| sin(beta)/sin(alpha)`).  They are DERIVED here (as rational functions of `a0`, `c`) by verifying in the Gram chart that each of the five
  triangles is a scaled copy of the tile (`TileCopy`) and that the stated incidences hold (`fig5_incidences`); nothing is postulated.
* "M lies on the segment O-BL" is the closing condition of the printed picture (the drawn picture has `M` between `O` and `BL`).

AMBIGUITIES: (1) the printed drawing is small and its angle labels do not match the drawn angles exactly; this reading was cross-checked
by the angle sum at every vertex (internal working notes); (2) Beeson has not said which figure he means;
(3) the text says only "similar constructions apply", so the picture is the only description of the construction.  We do NOT claim "the printed
figure is wrong"; we prove "the configuration read as above closes iff `a0^4 >= (1 - a0^2)^3`" and that for `a0^4 < (1 - a0^2)^3` two of its pieces
have a common interior point.  For that complementary range the Lean corpus covers the theorem by another construction
(`LaczL28.thm24_all_triples`, Beeson's Theorem 24).

The closing range is the existing L26 result: `fig5_closing_range_L26` is `LaczL26.thm24_fourth` re-exported with the hypothesis written as
`0 < Nfun a0` (the picture closes there).  `N(a0) = 0` never occurs for rational `a0` (`LaczL28.N_ne_zero`).
-/

namespace Erdos634.L95C.Fig5

open Erdos634.L95C.Chart

/-- `N(a0) = a0^4 - (1 - a0^2)^3 = a0^6 - 2 a0^4 + 3 a0^2 - 1` (Beeson's polynomial; Laczkovich's closing condition). -/
def Nfun (a0 : ℚ) : ℚ := a0 ^ 4 - (1 - a0 ^ 2) ^ 3

theorem Nfun_eq (a0 : ℚ) : Nfun a0 = a0 ^ 6 - 2 * a0 ^ 4 + 3 * a0 ^ 2 - 1 := by unfold Nfun; ring

/-- tile sides in the picture: `a = a0 c`, `b = (1 - a0^2) c`. -/
def sa (a0 c : ℚ) : ℚ := a0 * c
def sb (a0 c : ℚ) : ℚ := (1 - a0 ^ 2) * c

/-- Chart points (chart Gram parameter `g = a0`).  `O` is the origin. -/
def pO : Pt := (0, 0)
def pR1 (a0 c : ℚ) : Pt := (sb a0 c, 0)
def pL1 (a0 c : ℚ) : Pt := (0, sa a0 c)
def pBL (a0 c : ℚ) : Pt := (-(sa a0 c ^ 2 / sb a0 c), -(sa a0 c ^ 3 / (sb a0 c * c)))
def pR2 (a0 c : ℚ) : Pt := (sb a0 c, -(sb a0 c ^ 2 / sa a0 c))
def pM (a0 c : ℚ) : Pt := (-(sb a0 c ^ 2 * c / sa a0 c ^ 2), -(sb a0 c ^ 2 / sa a0 c))
def pP (a0 c : ℚ) : Pt := (sb a0 c, sa a0 c + sb a0 c ^ 2 / sa a0 c + sa a0 c * sb a0 c / c)
def pBR (a0 c : ℚ) : Pt := (sb a0 c, -(sa a0 c ^ 3 / (sb a0 c * c)))

section
variable (a0 c : ℚ) (ha0 : 0 < a0) (ha1 : a0 < 1) (hc : 0 < c)

include ha0 ha1 hc in
theorem fig5_nz : a0 ≠ 0 ∧ (1 - a0 ^ 2) ≠ 0 ∧ c ≠ 0 ∧ 0 < 1 - a0 ^ 2 := by
  have h1 : 0 < 1 - a0 ^ 2 := by nlinarith
  exact ⟨ha0.ne', h1.ne', hc.ne', h1⟩

include ha0 ha1 hc in
/-- Sizes forced by the shared sides: each of the five tiles is a scaled copy of the tile `(a, b, c)`. -/
theorem fig5_tiles :
    TileCopy a0 (sa a0 c) (sb a0 c) (c ^ 2) (1 / a0) (pP a0 c) (pR1 a0 c) (pL1 a0 c) ∧
    TileCopy a0 (sa a0 c) (sb a0 c) (c ^ 2) 1 (pR1 a0 c) (pL1 a0 c) pO ∧
    TileCopy a0 (sa a0 c) (sb a0 c) (c ^ 2) (a0 / (1 - a0 ^ 2)) (pL1 a0 c) (pBL a0 c) pO ∧
    TileCopy a0 (sa a0 c) (sb a0 c) (c ^ 2) ((1 - a0 ^ 2) / a0) (pR2 a0 c) pO (pR1 a0 c) ∧
    TileCopy a0 (sa a0 c) (sb a0 c) (c ^ 2) ((1 - a0 ^ 2) / a0 ^ 2) (pM a0 c) (pR2 a0 c) pO := by
  obtain ⟨h0, h1, h2, -⟩ := fig5_nz a0 c ha0 ha1 hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [TileCopy, dsq, qf, pP, pR1, pL1, pO, pBL, pR2, pM, sa, sb]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

include ha0 ha1 hc in
/-- The incidences of the picture, for EVERY admissible `a0` and `c`: `P, L1, BL` collinear (left side of `I`); `P, R1, R2, BR` on one line
(right side of `I`); `O, BL, M` collinear with `M = kappa BL`, `kappa = (1-a0^2)^3 / a0^4`; `M R2` and `BL BR` are both parallel to `e0`
(the base direction); `I` is isosceles with apex `P`. -/
theorem fig5_incidences :
    cross3 (pP a0 c) (pL1 a0 c) (pBL a0 c) = 0 ∧
    (pP a0 c).1 = (pR1 a0 c).1 ∧ (pR1 a0 c).1 = (pR2 a0 c).1 ∧ (pR2 a0 c).1 = (pBR a0 c).1 ∧
    pM a0 c = (((1 - a0 ^ 2) ^ 3 / a0 ^ 4) * (pBL a0 c).1, ((1 - a0 ^ 2) ^ 3 / a0 ^ 4) * (pBL a0 c).2) ∧
    (pM a0 c).2 = (pR2 a0 c).2 ∧ (pBL a0 c).2 = (pBR a0 c).2 ∧
    dsq a0 (pP a0 c) (pBL a0 c) = dsq a0 (pP a0 c) (pBR a0 c) := by
  obtain ⟨h0, h1, h2, -⟩ := fig5_nz a0 c ha0 ha1 hc
  refine ⟨?_, rfl, rfl, rfl, ?_, rfl, rfl, ?_⟩
  · simp only [cross3, pP, pL1, pBL, sa, sb]; field_simp; ring
  · simp only [pM, pBL, sa, sb, Prod.mk.injEq]; constructor <;> field_simp <;> ring
  · simp only [dsq, qf, pP, pBL, pBR, sa, sb]; field_simp; ring

include ha0 ha1 hc in
/-- The angles at `O`: consecutive rays `R1, L1, BL, R2` make the angle `gamma` (`cos gamma = -a0/2 = (a^2+b^2-c^2)/(2ab)`),
and `R2, R1` make the angle `beta` (`cos beta = a0 (3 - a0^2)/2 = (a^2+c^2-b^2)/(2ac)`); lengths `|OR1| = b`, `|OL1| = a`,
`|OBL| = a^2/b`, `|OR2| = b c/a`, all rational. -/
theorem fig5_angles_at_O :
    ip a0 (pR1 a0 c) (pL1 a0 c) = (-a0 / 2) * sb a0 c * sa a0 c ∧
    ip a0 (pL1 a0 c) (pBL a0 c) = (-a0 / 2) * sa a0 c * (sa a0 c ^ 2 / sb a0 c) ∧
    ip a0 (pBL a0 c) (pR2 a0 c) = (-a0 / 2) * (sa a0 c ^ 2 / sb a0 c) * (sb a0 c * c / sa a0 c) ∧
    ip a0 (pR2 a0 c) (pR1 a0 c) = (a0 * (3 - a0 ^ 2) / 2) * (sb a0 c * c / sa a0 c) * sb a0 c ∧
    qf a0 (pR1 a0 c) = sb a0 c ^ 2 ∧ qf a0 (pL1 a0 c) = sa a0 c ^ 2 ∧
    qf a0 (pBL a0 c) = (sa a0 c ^ 2 / sb a0 c) ^ 2 ∧ qf a0 (pR2 a0 c) = (sb a0 c * c / sa a0 c) ^ 2 ∧
    qf a0 (pM a0 c) = (sb a0 c ^ 2 * c / sa a0 c ^ 2) ^ 2 := by
  obtain ⟨h0, h1, h2, -⟩ := fig5_nz a0 c ha0 ha1 hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [ip, qf, pR1, pL1, pBL, pR2, pM, sa, sb]; field_simp; ring

include ha0 ha1 hc in
/-- Twice the signed chart area of `I = P BL BR` equals the signed areas of the five tiles plus the signed area of the trapezoid
(an identity for every `a0`, `c`).  The trapezoid's term is `- shoelace(BL, M, R2, BR) = c^2 (a0^6 - a0^2 + 1) N(a0) / (a0^3 (1 - a0^2)^2)`,
see `fig5_trap_area`. -/
theorem fig5_area_identity :
    cross3 (pP a0 c) (pBL a0 c) (pBR a0 c) =
      cross3 (pP a0 c) (pL1 a0 c) (pR1 a0 c) + cross3 (pL1 a0 c) pO (pR1 a0 c)
      - cross3 (pL1 a0 c) pO (pBL a0 c) - cross3 pO (pR1 a0 c) (pR2 a0 c) + cross3 pO (pM a0 c) (pR2 a0 c)
      + c ^ 2 * (a0 ^ 6 - a0 ^ 2 + 1) * Nfun a0 / (a0 ^ 3 * (1 - a0 ^ 2) ^ 2) := by
  obtain ⟨h0, h1, h2, -⟩ := fig5_nz a0 c ha0 ha1 hc
  simp only [cross3, Nfun, pP, pL1, pBL, pBR, pR1, pR2, pM, pO, sa, sb]
  field_simp; ring

include ha0 ha1 hc in
/-- The trapezoid's own (shoelace) area has the sign of `- N(a0)`: the five tiles leave exactly this much of `I`; it is `>= 0` iff `N(a0) >= 0`. -/
theorem fig5_trap_area :
    (pBL a0 c).1 * (pM a0 c).2 - (pM a0 c).1 * (pBL a0 c).2 + ((pM a0 c).1 * (pR2 a0 c).2 - (pR2 a0 c).1 * (pM a0 c).2)
    + ((pR2 a0 c).1 * (pBR a0 c).2 - (pBR a0 c).1 * (pR2 a0 c).2) + ((pBR a0 c).1 * (pBL a0 c).2 - (pBL a0 c).1 * (pBR a0 c).2)
    = - (c ^ 2 * (a0 ^ 6 - a0 ^ 2 + 1) * Nfun a0 / (a0 ^ 3 * (1 - a0 ^ 2) ^ 2)) := by
  obtain ⟨h0, h1, h2, -⟩ := fig5_nz a0 c ha0 ha1 hc
  simp only [Nfun, pBL, pBR, pR2, pM, sa, sb]
  field_simp; ring

include ha0 ha1 hc in
/-- **(i) Closure criterion, first half.**  `M` lies on the segment `O BL` (as the picture draws it) iff `N(a0) >= 0`, i.e. iff
`a0^4 >= (1 - a0^2)^3`, i.e. `a^4 >= b^3 c` (equivalently `|OM| <= |OBL|`). -/
theorem fig5_M_on_segment_iff :
    (∃ s : ℚ, 0 ≤ s ∧ s ≤ 1 ∧ pM a0 c = (s * (pBL a0 c).1, s * (pBL a0 c).2)) ↔ 0 ≤ Nfun a0 := by
  obtain ⟨h0, h1, h2, hb⟩ := fig5_nz a0 c ha0 ha1 hc
  obtain ⟨-, -, -, -, hM, -, -, -⟩ := fig5_incidences a0 c ha0 ha1 hc
  have hBL2 : (pBL a0 c).2 ≠ 0 := by
    simp only [pBL, sa, sb]
    have : 0 < a0 * c := by positivity
    have : 0 < (1 - a0 ^ 2) * c := by positivity
    have : 0 < (a0 * c) ^ 3 / (((1 - a0 ^ 2) * c) * c) := by positivity
    linarith
  have hk : 0 ≤ (1 - a0 ^ 2) ^ 3 / a0 ^ 4 := by positivity
  have ha4 : 0 < a0 ^ 4 := by positivity
  have hkle : (1 - a0 ^ 2) ^ 3 / a0 ^ 4 ≤ 1 ↔ 0 ≤ Nfun a0 := by
    rw [div_le_one ha4]; unfold Nfun; constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨s, hs0, hs1, hs⟩
    have e : s * (pBL a0 c).2 = ((1 - a0 ^ 2) ^ 3 / a0 ^ 4) * (pBL a0 c).2 := by
      have := congrArg Prod.snd (hs.symm.trans hM); simpa using this
    have := mul_right_cancel₀ hBL2 e
    rw [← hkle, ← this]; exact hs1
  · intro hN
    exact ⟨(1 - a0 ^ 2) ^ 3 / a0 ^ 4, hk, hkle.mpr hN, hM⟩

include ha0 ha1 hc in
/-- The four turns of the trapezoid `BL M R2 BR`, as closed forms: each is `(- N(a0))` times a positive number. -/
theorem fig5_turns :
    cross3 (pBR a0 c) (pBL a0 c) (pM a0 c) = c ^ 2 * (a0 ^ 4 - a0 ^ 2 + 1) * (- Nfun a0) / (a0 * (1 - a0 ^ 2) ^ 2) ∧
    cross3 (pBL a0 c) (pM a0 c) (pR2 a0 c) = c ^ 2 * (- Nfun a0) / a0 ^ 3 ∧
    cross3 (pM a0 c) (pR2 a0 c) (pBR a0 c) = c ^ 2 * (- Nfun a0) / a0 ^ 3 ∧
    cross3 (pR2 a0 c) (pBR a0 c) (pBL a0 c) = c ^ 2 * (a0 ^ 4 - a0 ^ 2 + 1) * (- Nfun a0) / (a0 * (1 - a0 ^ 2) ^ 2) ∧
    cross3 pO (pM a0 c) (pR2 a0 c) = c ^ 2 * (1 - a0 ^ 2) ^ 3 / a0 ^ 3 := by
  obtain ⟨h0, h1, h2, -⟩ := fig5_nz a0 c ha0 ha1 hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [cross3, Nfun, pBL, pBR, pR2, pM, pO, sa, sb]; field_simp; ring

include ha0 ha1 hc in
/-- The trapezoid is a convex quadrilateral whenever `N(a0) ≠ 0` (turns of one strict sign: `> 0` for `N < 0`, `< 0` for `N > 0`). -/
theorem fig5_trap_convex (hN : Nfun a0 ≠ 0) : ConvQuad (pBL a0 c) (pM a0 c) (pR2 a0 c) (pBR a0 c) := by
  obtain ⟨h0, h1, h2, hb⟩ := fig5_nz a0 c ha0 ha1 hc
  obtain ⟨t1, t2, t3, t4, -⟩ := fig5_turns a0 c ha0 ha1 hc
  have hq : 0 < a0 ^ 4 - a0 ^ 2 + 1 := by nlinarith [sq_nonneg (a0 ^ 2 - 1 / 2)]
  have hd1 : 0 < a0 * (1 - a0 ^ 2) ^ 2 := by positivity
  have hd2 : 0 < a0 ^ 3 := by positivity
  have hc2 : 0 < c ^ 2 := by positivity
  rcases lt_or_gt_of_ne hN with hn | hn
  · left
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [t1]; exact div_pos (mul_pos (mul_pos hc2 hq) (by linarith)) hd1
    · rw [t2]; exact div_pos (mul_pos hc2 (by linarith)) hd2
    · rw [t3]; exact div_pos (mul_pos hc2 (by linarith)) hd2
    · rw [t4]; exact div_pos (mul_pos (mul_pos hc2 hq) (by linarith)) hd1
  · right
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [t1]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hc2 hq) (by linarith)) hd1
    · rw [t2]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc2 (by linarith)) hd2
    · rw [t3]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc2 (by linarith)) hd2
    · rw [t4]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hc2 hq) (by linarith)) hd1

include ha0 ha1 hc in
/-- **(i) Closure criterion, second half = FAILURE for every `a0` with `N(a0) < 0`.**  The trapezoid is a convex quadrilateral, and the point
`q = (BL + M + R2 + BR)/4` (centroid of its vertices) is an interior point both of the trapezoid `BL M R2 BR` and of the tile `O M R2`.
So the six pieces are not interior-disjoint: they do NOT form a dissection of `I`. -/
theorem fig5_overlap_of_neg (hN : Nfun a0 < 0) :
    ConvQuad (pBL a0 c) (pM a0 c) (pR2 a0 c) (pBR a0 c) ∧
    ∃ q : Pt, IntQuad (pBL a0 c) (pM a0 c) (pR2 a0 c) (pBR a0 c) q ∧ IntTri pO (pM a0 c) (pR2 a0 c) q := by
  obtain ⟨h0, h1, h2, hb⟩ := fig5_nz a0 c ha0 ha1 hc
  obtain ⟨t1, t2, t3, t4, t5⟩ := fig5_turns a0 c ha0 ha1 hc
  have hconv := fig5_trap_convex a0 c ha0 ha1 hc hN.ne
  have hd2 : 0 < a0 ^ 3 := by positivity
  have hc2 : 0 < c ^ 2 := by positivity
  have hB3 : 0 < (1 - a0 ^ 2) ^ 3 := by positivity
  have hB2 : 0 < (1 - a0 ^ 2) ^ 2 := by positivity
  refine ⟨hconv, (((pBL a0 c).1 + (pM a0 c).1 + (pR2 a0 c).1 + (pBR a0 c).1) / 4,
    ((pBL a0 c).2 + (pM a0 c).2 + (pR2 a0 c).2 + (pBR a0 c).2) / 4), ?_, ?_⟩
  · refine ⟨?_, 1 / 4, 1 / 4, 1 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    · rw [t2]; exact (div_pos (mul_pos hc2 (by linarith)) hd2).ne'
    · ext <;> simp <;> ring
  · have hx : 0 < a0 ^ 8 - 3 * a0 ^ 6 + 7 * a0 ^ 4 - 4 * a0 ^ 2 + 1 := by
      nlinarith [sq_nonneg (a0 ^ 4 - 3 / 2 * a0 ^ 2), sq_nonneg (a0 ^ 2 - 8 / 19)]
    have hy : 0 < a0 ^ 6 - a0 ^ 2 + 1 := by
      nlinarith [sq_nonneg (a0 ^ 2), mul_pos (mul_pos ha0 ha0) (show 0 < 1 - a0 ^ 2 by linarith), pow_pos ha0 6]
    refine ⟨?_, -Nfun a0 / (2 * (1 - a0 ^ 2) ^ 3), (a0 ^ 8 - 3 * a0 ^ 6 + 7 * a0 ^ 4 - 4 * a0 ^ 2 + 1) / (4 * (1 - a0 ^ 2) ^ 3),
      (a0 ^ 6 - a0 ^ 2 + 1) / (4 * (1 - a0 ^ 2) ^ 2), ?_, ?_, ?_, ?_, ?_⟩
    · rw [t5]; positivity
    · exact div_pos (by linarith) (by positivity)
    · exact div_pos hx (by positivity)
    · exact div_pos hy (by positivity)
    · simp only [Nfun]; field_simp; ring
    · refine Prod.ext ?_ ?_ <;>
      · simp only [pO, pM, pR2, pBL, pBR, sa, sb]; field_simp; ring

include ha0 ha1 hc in
/-- Dichotomy for rational `a0`: `N(a0) = 0` never occurs (`LaczL28.N_ne_zero`, Beeson's Lemma 52), so either the picture closes strictly
(`M` strictly between `O` and `BL`; this is the range of `LaczL26.thm24_fourth`) or two of its pieces overlap. -/
theorem fig5_dichotomy :
    (0 < Nfun a0 ∧ ∃ s : ℚ, 0 < s ∧ s < 1 ∧ pM a0 c = (s * (pBL a0 c).1, s * (pBL a0 c).2)) ∨
    (Nfun a0 < 0 ∧ ConvQuad (pBL a0 c) (pM a0 c) (pR2 a0 c) (pBR a0 c) ∧
      ∃ q : Pt, IntQuad (pBL a0 c) (pM a0 c) (pR2 a0 c) (pBR a0 c) q ∧ IntTri pO (pM a0 c) (pR2 a0 c) q) := by
  have hne : Nfun a0 ≠ 0 := Erdos634.LaczL28.N_ne_zero a0 ha0 ha1
  obtain ⟨h0, h1, h2, hb⟩ := fig5_nz a0 c ha0 ha1 hc
  obtain ⟨-, -, -, -, hM, -, -, -⟩ := fig5_incidences a0 c ha0 ha1 hc
  rcases lt_or_gt_of_ne hne with hn | hn
  · exact Or.inr ⟨hn, fig5_overlap_of_neg a0 c ha0 ha1 hc hn⟩
  · refine Or.inl ⟨hn, (1 - a0 ^ 2) ^ 3 / a0 ^ 4, by positivity, ?_, hM⟩
    have ha4 : 0 < a0 ^ 4 := by positivity
    rw [div_lt_one ha4]; unfold Nfun at hn; linarith

end

/-! ### (ii) The concrete failure certificate: tile `(2, 3, 4)`, `a0 = 1/2`, `c = 4`, `|OR1| = 3` -/

theorem fig5_tile234_points :
    pR1 (1 / 2) 4 = (3, 0) ∧ pL1 (1 / 2) 4 = (0, 2) ∧ pBL (1 / 2) 4 = (-4 / 3, -2 / 3) ∧ pR2 (1 / 2) 4 = (3, -9 / 2) ∧
    pM (1 / 2) 4 = (-9, -9 / 2) ∧ pP (1 / 2) 4 = (3, 8) ∧ pBR (1 / 2) 4 = (3, -2 / 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [pR1, pL1, pBL, pR2, pM, pP, pBR, sa, sb]; norm_num

/-- **(ii) FAILURE CERTIFICATE for the tile `(2, 3, 4)`** (`a0 = 1/2`, `N(a0) = -23/64 < 0`), scaled so that `|OR1| = 3`:
the tiles are copies of `(2,3,4)` (`fig5_tiles`), `|OL1|^2 = 4`, `|OR1|^2 = 9`, `|L1R1|^2 = 16`, `|OBL| = 4/3` (squared: `16/9`), `|OR2| = 6`, `|OM| = 9`
(squared: `81`), so `M` lies on the ray `O -> BL` at distance `9 > 4/3` (`M = (27/4) BL`), beyond the vertex `BL`; the trapezoid `BL M R2 BR` is convex
and the explicit point `q = (-13/12, -31/12)` (chart coordinates) is an interior point of the trapezoid (weights `1/4` each) and of the tile `O M R2`
(weights `23/54, 101/432, 49/144`).  Hence the six pieces do not form a dissection of the triangle `P BL BR`. -/
theorem fig5_fail_tile234 :
    Nfun (1 / 2) = -23 / 64 ∧
    qf (1 / 2) (pR1 (1 / 2) 4) = 3 ^ 2 ∧ qf (1 / 2) (pL1 (1 / 2) 4) = 2 ^ 2 ∧ dsq (1 / 2) (pL1 (1 / 2) 4) (pR1 (1 / 2) 4) = 4 ^ 2 ∧
    dsq (1 / 2) pO (pBL (1 / 2) 4) = (4 / 3) ^ 2 ∧ dsq (1 / 2) pO (pR2 (1 / 2) 4) = 6 ^ 2 ∧ dsq (1 / 2) pO (pM (1 / 2) 4) = 9 ^ 2 ∧
    pM (1 / 2) 4 = ((27 / 4) * (pBL (1 / 2) 4).1, (27 / 4) * (pBL (1 / 2) 4).2) ∧
    ConvQuad (pBL (1 / 2) 4) (pM (1 / 2) 4) (pR2 (1 / 2) 4) (pBR (1 / 2) 4) ∧
    IntQuad (pBL (1 / 2) 4) (pM (1 / 2) 4) (pR2 (1 / 2) 4) (pBR (1 / 2) 4) (-13 / 12, -31 / 12) ∧
    IntTri pO (pM (1 / 2) 4) (pR2 (1 / 2) 4) (-13 / 12, -31 / 12) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := fig5_tile234_points
  have hN : Nfun (1 / 2) = -23 / 64 := by unfold Nfun; norm_num
  refine ⟨hN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]; simp only [qf]; norm_num
  · rw [e2]; simp only [qf]; norm_num
  · rw [e1, e2]; simp only [dsq, qf]; norm_num
  · rw [e3]; simp only [dsq, qf, pO]; norm_num
  · rw [e4]; simp only [dsq, qf, pO]; norm_num
  · rw [e5]; simp only [dsq, qf, pO]; norm_num
  · rw [e5, e3]; norm_num
  · exact fig5_trap_convex (1 / 2) 4 (by norm_num) (by norm_num) (by norm_num) (by rw [hN]; norm_num)
  · rw [e3, e5, e4, e7]
    refine ⟨?_, 1 / 4, 1 / 4, 1 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    · simp only [cross3]; norm_num
    · norm_num
  · rw [e5, e4]
    refine ⟨?_, 23 / 54, 101 / 432, 49 / 144, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    · simp only [cross3, pO]; norm_num
    · simp only [pO]; norm_num

/-! ### a closing witness: tile `(20, 9, 25)`, `a0 = 4/5`, `c = 25` (`N = 5671/15625 > 0`) -/

/-- **Witness for the closing side of the iff**: for the tile `(20, 9, 25)` (`sin(alpha/2) = 2/5`) the same configuration closes: `M = (729/6400) BL`
lies strictly between `O` and `BL`, the trapezoid is convex with the opposite orientation, and its shoelace area is positive (`fig5_trap_area`). -/
theorem fig5_closes_tile_20_9_25 :
    Nfun (4 / 5) = 5671 / 15625 ∧ 0 < Nfun (4 / 5) ∧
    pM (4 / 5) 25 = ((729 / 6400) * (pBL (4 / 5) 25).1, (729 / 6400) * (pBL (4 / 5) 25).2) ∧
    (∃ s : ℚ, 0 ≤ s ∧ s ≤ 1 ∧ pM (4 / 5) 25 = (s * (pBL (4 / 5) 25).1, s * (pBL (4 / 5) 25).2)) ∧
    ConvQuad (pBL (4 / 5) 25) (pM (4 / 5) 25) (pR2 (4 / 5) 25) (pBR (4 / 5) 25) ∧
    pR1 (4 / 5) 25 = (9, 0) ∧ pL1 (4 / 5) 25 = (0, 20) ∧ pBL (4 / 5) 25 = (-400 / 9, -320 / 9) ∧ pR2 (4 / 5) 25 = (9, -81 / 20) ∧
    pM (4 / 5) 25 = (-81 / 16, -81 / 20) ∧ pP (4 / 5) 25 = (9, 125 / 4) ∧ pBR (4 / 5) 25 = (9, -320 / 9) := by
  have hN : Nfun (4 / 5) = 5671 / 15625 := by unfold Nfun; norm_num
  have hpts : pR1 (4 / 5) 25 = (9, 0) ∧ pL1 (4 / 5) 25 = (0, 20) ∧ pBL (4 / 5) 25 = (-400 / 9, -320 / 9) ∧
      pR2 (4 / 5) 25 = (9, -81 / 20) ∧ pM (4 / 5) 25 = (-81 / 16, -81 / 20) ∧ pP (4 / 5) 25 = (9, 125 / 4) ∧
      pBR (4 / 5) 25 = (9, -320 / 9) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [pR1, pL1, pBL, pR2, pM, pP, pBR, sa, sb]; norm_num
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hpts
  have hM : pM (4 / 5) 25 = ((729 / 6400) * (pBL (4 / 5) 25).1, (729 / 6400) * (pBL (4 / 5) 25).2) := by
    rw [e5, e3]; norm_num
  refine ⟨hN, by rw [hN]; norm_num, hM, ⟨729 / 6400, by norm_num, by norm_num, hM⟩, ?_, e1, e2, e3, e4, e5, e6, e7⟩
  exact fig5_trap_convex (4 / 5) 25 (by norm_num) (by norm_num) (by norm_num) (by rw [hN]; norm_num)

/-! ### Bridge to the existing L26 / L28 results -/

/-- **Bridge (iii)**: the hypothesis of `LaczL26.thm24_fourth` (the printed picture, range `N > 0`) is literally `0 < Nfun a0`; this is the closing
range of the configuration above.  Re-export of `thm24_fourth` with the hypothesis written as `0 < Nfun a0`. -/
theorem fig5_closing_range_L26 (R : Erdos634.LaczL22.RTri) (a0 : ℚ) (ha0 : 0 < a0) (ha1 : a0 < 1)
    (hA : R.a = a0 * R.c) (hB : R.b = (1 - a0 ^ 2) * R.c) (hN : 0 < Nfun a0) :
    type_of% (Erdos634.LaczL26.thm24_fourth R a0 ha0 ha1 hA hB hN) :=
  Erdos634.LaczL26.thm24_fourth R a0 ha0 ha1 hA hB hN

/-- `N(a0) = 0` never occurs for rational `a0 in (0,1)` (re-export of `LaczL28.N_ne_zero`, Beeson's Lemma 52). -/
theorem fig5_N_ne_zero (a0 : ℚ) (ha0 : 0 < a0) (ha1 : a0 < 1) : Nfun a0 ≠ 0 :=
  Erdos634.LaczL28.N_ne_zero a0 ha0 ha1

/-- The L26 hypothesis, the closing criterion of the picture and Beeson's `x^3 < (1-x)^2` (`x = b/c = 1 - a0^2`) are the same inequality. -/
theorem fig5_N_forms (a0 : ℚ) :
    Nfun a0 = a0 ^ 4 - (1 - a0 ^ 2) ^ 3 ∧ Nfun a0 = (1 - (1 - a0 ^ 2)) ^ 2 - (1 - a0 ^ 2) ^ 3 ∧
    (0 < Nfun a0 ↔ (1 - a0 ^ 2) ^ 3 < (1 - (1 - a0 ^ 2)) ^ 2) := by
  refine ⟨rfl, by unfold Nfun; ring, ?_⟩
  unfold Nfun; constructor <;> intro h <;> nlinarith [h]

end Erdos634.L95C.Fig5

#print axioms Erdos634.L95C.Fig5.fig5_tiles
#print axioms Erdos634.L95C.Fig5.fig5_incidences
#print axioms Erdos634.L95C.Fig5.fig5_M_on_segment_iff
#print axioms Erdos634.L95C.Fig5.fig5_overlap_of_neg
#print axioms Erdos634.L95C.Fig5.fig5_dichotomy
#print axioms Erdos634.L95C.Fig5.fig5_fail_tile234
#print axioms Erdos634.L95C.Fig5.fig5_closes_tile_20_9_25
#print axioms Erdos634.L95C.Fig5.fig5_closing_range_L26
