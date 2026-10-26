import Erdos634.Draft.L95CChart

/-!
# L95C Fig7Fail: the second and the fifth picture of Laczkovich's Fig. 7 close iff `alpha >= beta` (Stage B2, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Thm 2.5, Fig. 7), Beeson (arXiv 1206.2229), Beeson-Zhang, Zhang,
Roșu, Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.

## The reading (EXACTLY what is formalized; the printed drawings are schematic)

Tile `(a, b, c)` with `a, b` the sides opposite `alpha, beta`, `alpha + beta = pi/3`, `gamma = 2 pi/3`, `c^2 = a^2 + a b + b^2`
(law of cosines for `gamma = 2 pi/3`; `a, b, c` rational for the tiles of Thm 2.5, but only `a, b > 0` is used here).  Chart:
`g = 1`, i.e. unit vectors `e0, e1` at angle `2 pi/3` (`qf 1 (x,y) = x^2 + x y... - x y`); the three rays from the interior point `Z`
(`3 gamma = 2 pi`) are `e0`, `e1`, `-e0-e1`.  Throughout `csq = a^2 + a b + b^2 = c^2`.

### Fifth picture ("equilateral", target `(alpha+beta)^3`, 3 tiles + trapezoid)
`Z = (0,0)`, `A = (ab, 0)` apex, `BL = (0, a^2)`, `R2 = (-b^2, -b^2)`, `M = (0, b^3/a)` on the ray `Z -> BL`, `BR = (-a^2, -ab)`.
Pieces: tiles `A Z BL` (copy of the tile scaled by `a`, angle `alpha` at `A`, `gamma` at `Z`), `A Z R2` (scale `b`, angle `beta` at `A`),
`Z M R2` (scale `b^2/a`, angle `gamma` at `Z`, `alpha` at `M`, `beta` at `R2`), and the trapezoid `BL M R2 BR` with `M R2 || BL BR`
(the chord parallel to the base); `A, R2, BR` collinear; big triangle `A BL BR` equilateral.  The drawing has `M` between `Z` and `BL`.

### Second picture (target `(2 alpha, 2 beta, alpha + beta)`: apex bisector cut, 3 pieces + trapezoid)
`Z = (0,0)` on the apex bisector, `ap = (b, 0)` apex, `L1 = (0, a)`, `R = (-a, -a)`, `zeta = (a-b)/(2a+b)`, `Z' = zeta R`,
`B0 = (a (b-a)/(2a+b), a csq/(b (2a+b)))`.  Pieces: tiles `ap L1 Z` and `ap Z R` (both copies of the tile, scale 1), tile `B0 Z' R` (copy,
scale `a (a+2b)/(b (2a+b))`), trapezoid `B0 Z' Z L1` (`B0 Z' || L1 Z`; Lemma 2.2(ii)); `ap, L1, B0` are collinear (left side of the big
triangle `B0 R ap`).  The drawing has `L1` between `ap` and `B0`.

Closure criteria proved here: fifth picture closes iff `M` is on the segment `Z BL` iff `(b/a)^3 <= 1` iff `b <= a` iff `sin beta <= sin alpha`
iff `alpha >= pi/6`; second picture closes iff `L1` is on the segment `ap B0` iff `b <= a`.  (The `alpha >= pi/6` translation is in `L95CFig7Swap`.)
For `a < b` two pieces of each picture share an interior point.  For the tile `(3, 5, 7)` with `alpha` opposite 3: fifth picture `|ZM| / |ZBL| =
(5/3)^3 = 125/27`.  The remedy (exchange `alpha`, `beta`, i.e. `a`, `b`) is `L95CFig7Swap`.

AMBIGUITIES: as in `L95CFig5Fail` (the printed drawings are small; Beeson has not said which figure he means; the statement is "the configuration
read as above closes iff ...", not "the printed figure is wrong").
-/

namespace Erdos634.L95C.Fig7

open Erdos634.L95C.Chart

def csq (a b : ℚ) : ℚ := a ^ 2 + a * b + b ^ 2

/-! ## Fifth picture -/
def eZ : Pt := (0, 0)
def eA (a b : ℚ) : Pt := (a * b, 0)
def eBL (a : ℚ) : Pt := (0, a ^ 2)
def eR2 (b : ℚ) : Pt := (-b ^ 2, -b ^ 2)
def eM (a b : ℚ) : Pt := (0, b ^ 3 / a)
def eBR (a b : ℚ) : Pt := (-a ^ 2, -(a * b))

section E
variable (a b : ℚ) (ha : 0 < a) (hb : 0 < b)

include ha hb in
theorem fig7e_tiles :
    TileCopy 1 a b (csq a b) a (eA a b) (eBL a) eZ ∧
    TileCopy 1 a b (csq a b) b (eR2 b) (eA a b) eZ ∧
    TileCopy 1 a b (csq a b) (b ^ 2 / a) (eM a b) (eR2 b) eZ := by
  have h0 : a ≠ 0 := ha.ne'
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [TileCopy, dsq, qf, csq, eA, eBL, eZ, eR2, eM]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

include ha hb in
theorem fig7e_incidences :
    cross3 eZ (eBL a) (eM a b) = 0 ∧ cross3 (eA a b) (eR2 b) (eBR a b) = 0 ∧
    ((eR2 b).1 - (eM a b).1) * ((eBR a b).2 - (eBL a).2) - ((eR2 b).2 - (eM a b).2) * ((eBR a b).1 - (eBL a).1) = 0 ∧
    eM a b = (((b / a) ^ 3) * (eBL a).1, ((b / a) ^ 3) * (eBL a).2) ∧
    dsq 1 (eA a b) (eBL a) = dsq 1 (eA a b) (eBR a b) ∧ dsq 1 (eA a b) (eBL a) = dsq 1 (eBL a) (eBR a b) := by
  have h0 : a ≠ 0 := ha.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [cross3, eZ, eBL, eM]; ring
  · simp only [cross3, eA, eR2, eBR]; ring
  · simp only [eR2, eM, eBR, eBL]; field_simp; ring
  · simp only [eM, eBL, Prod.mk.injEq]; constructor <;> field_simp <;> ring
  · simp only [dsq, qf, eA, eBL, eBR]; ring
  · simp only [dsq, qf, eA, eBL, eBR]; ring

include ha hb in
/-- Fifth picture, closure criterion (first half): `M` is on the segment `Z BL` iff `b <= a` (iff `(b/a)^3 <= 1`). -/
theorem fig7e_M_on_segment_iff :
    (∃ s : ℚ, 0 ≤ s ∧ s ≤ 1 ∧ eM a b = (s * (eBL a).1, s * (eBL a).2)) ↔ b ≤ a := by
  obtain ⟨-, -, -, hM, -, -⟩ := fig7e_incidences a b ha hb
  have hBL2 : (eBL a).2 ≠ 0 := by simp only [eBL]; positivity
  have hk : 0 ≤ (b / a) ^ 3 := by positivity
  have hkle : (b / a) ^ 3 ≤ 1 ↔ b ≤ a := by
    rw [pow_le_one_iff_of_nonneg (by positivity) (by norm_num), div_le_one ha]
  constructor
  · rintro ⟨s, hs0, hs1, hs⟩
    have e : s * (eBL a).2 = (b / a) ^ 3 * (eBL a).2 := by
      have := congrArg Prod.snd (hs.symm.trans hM); simpa using this
    have := mul_right_cancel₀ hBL2 e
    rw [← hkle, ← this]; exact hs1
  · intro h; exact ⟨(b / a) ^ 3, hk, hkle.mpr h, hM⟩

include ha hb in
theorem fig7e_turns :
    cross3 (eBR a b) (eBL a) (eM a b) = a * (b - a) * csq a b ∧
    cross3 (eBL a) (eM a b) (eR2 b) = b ^ 2 * (b - a) * csq a b / a ∧
    cross3 (eM a b) (eR2 b) (eBR a b) = b ^ 2 * (b - a) * csq a b / a ∧
    cross3 (eR2 b) (eBR a b) (eBL a) = a * (b - a) * csq a b ∧
    cross3 eZ (eM a b) (eR2 b) = b ^ 5 / a := by
  have h0 : a ≠ 0 := ha.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [cross3, csq, eBR, eBL, eM, eR2, eZ]; field_simp; ring

include ha hb in
theorem fig7e_convex (hab : a ≠ b) : ConvQuad (eBL a) (eM a b) (eR2 b) (eBR a b) := by
  obtain ⟨t1, t2, t3, t4, -⟩ := fig7e_turns a b ha hb
  have hc : 0 < csq a b := by unfold csq; positivity
  have hb2 : 0 < b ^ 2 := pow_pos hb 2
  rcases lt_or_gt_of_ne hab with h | h
  · have hba : 0 < b - a := by linarith
    left
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [t1]; exact mul_pos (mul_pos ha hba) hc
    · rw [t2]; exact div_pos (mul_pos (mul_pos hb2 hba) hc) ha
    · rw [t3]; exact div_pos (mul_pos (mul_pos hb2 hba) hc) ha
    · rw [t4]; exact mul_pos (mul_pos ha hba) hc
  · have hba : b - a < 0 := by linarith
    right
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [t1]; exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha hba) hc
    · rw [t2]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hb2 hba) hc) ha
    · rw [t3]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hb2 hba) hc) ha
    · rw [t4]; exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha hba) hc

include ha hb in
/-- **Fifth picture FAILS for `a < b`** (`alpha < beta`, i.e. `alpha < pi/6`): the trapezoid is convex and the centroid of its vertices is an interior point
both of the trapezoid `BL M R2 BR` and of the tile `Z M R2`. -/
theorem fig7e_overlap_of_lt (hab : a < b) :
    ConvQuad (eBL a) (eM a b) (eR2 b) (eBR a b) ∧
    ∃ q : Pt, IntQuad (eBL a) (eM a b) (eR2 b) (eBR a b) q ∧ IntTri eZ (eM a b) (eR2 b) q := by
  have h0 : a ≠ 0 := ha.ne'
  obtain ⟨t1, t2, t3, t4, t5⟩ := fig7e_turns a b ha hb
  have hc : 0 < csq a b := by unfold csq; positivity
  have hb2 : 0 < b ^ 2 := pow_pos hb 2
  have hba : 0 < b - a := by linarith
  refine ⟨fig7e_convex a b ha hb hab.ne, (((eBL a).1 + (eM a b).1 + (eR2 b).1 + (eBR a b).1) / 4,
    ((eBL a).2 + (eM a b).2 + (eR2 b).2 + (eBR a b).2) / 4), ?_, ?_⟩
  · refine ⟨?_, 1 / 4, 1 / 4, 1 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    · rw [t2]; exact (div_pos (mul_pos (mul_pos hb2 hba) hc) ha).ne'
    · ext <;> simp <;> ring
  · have hb3 : 0 < b ^ 3 := by positivity
    have h3 : a ^ 3 < b ^ 3 := by nlinarith [mul_pos ha ha, mul_pos hb hb, sq_nonneg (a - b)]
    have hx : 0 < 2 * a ^ 3 + b ^ 3 - a ^ 2 * b := by
      nlinarith [mul_pos (mul_pos hb hba) (add_pos ha hb), pow_pos ha 3]
    refine ⟨?_, (b ^ 3 - a ^ 3) / (2 * b ^ 3), (2 * a ^ 3 + b ^ 3 - a ^ 2 * b) / (4 * b ^ 3), (b ^ 2 + a ^ 2) / (4 * b ^ 2),
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [t5]; positivity
    · exact div_pos (sub_pos.mpr h3) (by positivity)
    · exact div_pos hx (by positivity)
    · positivity
    · field_simp; ring
    · refine Prod.ext ?_ ?_ <;>
      · simp only [eZ, eM, eR2, eBL, eBR]; field_simp; ring
end E

/-! ## Second picture -/
def sZ : Pt := (0, 0)
def sAp (b : ℚ) : Pt := (b, 0)
def sL1 (a : ℚ) : Pt := (0, a)
def sR (a : ℚ) : Pt := (-a, -a)
def sZp (a b : ℚ) : Pt := (a * (b - a) / (2 * a + b), a * (b - a) / (2 * a + b))
def sB0 (a b : ℚ) : Pt := (a * (b - a) / (2 * a + b), a * csq a b / (b * (2 * a + b)))

section S
variable (a b : ℚ) (ha : 0 < a) (hb : 0 < b)

include ha hb in
theorem fig7s_tiles :
    TileCopy 1 a b (csq a b) 1 (sAp b) (sL1 a) sZ ∧
    TileCopy 1 a b (csq a b) 1 (sAp b) (sR a) sZ ∧
    TileCopy 1 a b (csq a b) (a * (a + 2 * b) / (b * (2 * a + b))) (sR a) (sB0 a b) (sZp a b) := by
  have h0 : a ≠ 0 := ha.ne'
  have h1 : b ≠ 0 := hb.ne'
  have h2 : 2 * a + b ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [TileCopy, dsq, qf, csq, sAp, sL1, sZ, sR, sB0, sZp]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

include ha hb in
theorem fig7s_incidences :
    cross3 (sAp b) (sL1 a) (sB0 a b) = 0 ∧ cross3 sZ (sR a) (sZp a b) = 0 ∧
    (sB0 a b).1 = (sZp a b).1 ∧ sZ.1 = (sL1 a).1 ∧ dsq 1 (sAp b) (sR a) = csq a b ∧ dsq 1 (sAp b) (sL1 a) = csq a b := by
  have h0 : a ≠ 0 := ha.ne'
  have h1 : b ≠ 0 := hb.ne'
  have h2 : 2 * a + b ≠ 0 := by positivity
  refine ⟨?_, ?_, rfl, rfl, ?_, ?_⟩
  · simp only [cross3, sAp, sL1, sB0, csq]; field_simp; ring
  · simp only [cross3, sZ, sR, sZp]; field_simp; ring
  · simp only [dsq, qf, sAp, sR, csq]; ring
  · simp only [dsq, qf, sAp, sL1, csq]; ring

include ha hb in
/-- Second picture, closure criterion (first half): `L1` is on the segment `ap B0` (the left side of the big triangle, as drawn) iff `b <= a`. -/
theorem fig7s_L1_on_segment_iff :
    (∃ τ : ℚ, 0 ≤ τ ∧ τ ≤ 1 ∧
      sL1 a = ((sAp b).1 + τ * ((sB0 a b).1 - (sAp b).1), (sAp b).2 + τ * ((sB0 a b).2 - (sAp b).2))) ↔ b ≤ a := by
  have h0 : a ≠ 0 := ha.ne'
  have h1 : b ≠ 0 := hb.ne'
  have hD : 0 < 2 * a + b := by positivity
  have hc : 0 < csq a b := by unfold csq; positivity
  have hτ : sL1 a = ((sAp b).1 + (b * (2 * a + b) / csq a b) * ((sB0 a b).1 - (sAp b).1),
      (sAp b).2 + (b * (2 * a + b) / csq a b) * ((sB0 a b).2 - (sAp b).2)) := by
    simp only [sL1, sAp, sB0, csq, Prod.mk.injEq]
    have hc' : a ^ 2 + a * b + b ^ 2 ≠ 0 := by have := hc; unfold csq at this; exact this.ne'
    constructor <;> field_simp <;> ring
  constructor
  · rintro ⟨τ, h0τ, h1τ, hτ'⟩
    have e : (0 : ℚ) = b + τ * ((a * (b - a) / (2 * a + b)) - b) := by
      have := congrArg Prod.fst hτ'; simpa [sL1, sAp, sB0] using this
    have e2 : τ * csq a b = b * (2 * a + b) := by
      unfold csq; field_simp at e; nlinarith [e]
    have : b * (2 * a + b) ≤ csq a b := by nlinarith [mul_le_mul_of_nonneg_right h1τ hc.le]
    unfold csq at this; nlinarith [mul_pos ha hb]
  · intro h
    refine ⟨b * (2 * a + b) / csq a b, by positivity, ?_, hτ⟩
    rw [div_le_one hc]; unfold csq; nlinarith [mul_pos ha hb, mul_nonneg ha.le (sub_nonneg.mpr h)]

include ha hb in
theorem fig7s_turns :
    cross3 (sL1 a) (sB0 a b) (sZp a b) = a ^ 3 * (a - b) * (a + 2 * b) / (b * (2 * a + b) ^ 2) ∧
    cross3 (sB0 a b) (sZp a b) sZ = a ^ 3 * (a - b) * (a + 2 * b) / (b * (2 * a + b) ^ 2) ∧
    cross3 (sZp a b) sZ (sL1 a) = a ^ 2 * (a - b) / (2 * a + b) ∧
    cross3 sZ (sL1 a) (sB0 a b) = a ^ 2 * (a - b) / (2 * a + b) ∧
    cross3 (sAp b) (sL1 a) sZ = a * b := by
  have h0 : a ≠ 0 := ha.ne'
  have h1 : b ≠ 0 := hb.ne'
  have h2 : 2 * a + b ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [cross3, csq, sL1, sB0, sZp, sZ, sAp]; field_simp; ring

include ha hb in
theorem fig7s_convex (hab : a ≠ b) : ConvQuad (sB0 a b) (sZp a b) sZ (sL1 a) := by
  obtain ⟨t1, t2, t3, t4, -⟩ := fig7s_turns a b ha hb
  have hD : 0 < 2 * a + b := by positivity
  have hp : 0 < a ^ 3 * (a + 2 * b) / (b * (2 * a + b) ^ 2) := by positivity
  have hq : 0 < a ^ 2 / (2 * a + b) := by positivity
  have e1 : a ^ 3 * (a - b) * (a + 2 * b) / (b * (2 * a + b) ^ 2) = (a - b) * (a ^ 3 * (a + 2 * b) / (b * (2 * a + b) ^ 2)) := by
    field_simp
  have e2 : a ^ 2 * (a - b) / (2 * a + b) = (a - b) * (a ^ 2 / (2 * a + b)) := by field_simp
  rcases lt_or_gt_of_ne hab with h | h
  · right
    have hn : a - b < 0 := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [t1, e1]; exact mul_neg_of_neg_of_pos hn hp
    · rw [t2, e1]; exact mul_neg_of_neg_of_pos hn hp
    · rw [t3, e2]; exact mul_neg_of_neg_of_pos hn hq
    · rw [t4, e2]; exact mul_neg_of_neg_of_pos hn hq
  · left
    have hn : 0 < a - b := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [t1, e1]; exact mul_pos hn hp
    · rw [t2, e1]; exact mul_pos hn hp
    · rw [t3, e2]; exact mul_pos hn hq
    · rw [t4, e2]; exact mul_pos hn hq

include ha hb in
/-- **Second picture FAILS for `a < b`** (`alpha < pi/6`): the trapezoid `B0 Z' Z L1` is convex and the centroid of its vertices is an interior point both
of the trapezoid and of the tile `ap L1 Z`.  (In this range `L1` lies beyond `B0` on the ray `ap -> L1`, the whole trapezoid lies inside the tile.) -/
theorem fig7s_overlap_of_lt (hab : a < b) :
    ConvQuad (sB0 a b) (sZp a b) sZ (sL1 a) ∧
    ∃ q : Pt, IntQuad (sB0 a b) (sZp a b) sZ (sL1 a) q ∧ IntTri (sAp b) (sL1 a) sZ q := by
  have h0 : a ≠ 0 := ha.ne'
  have h1 : b ≠ 0 := hb.ne'
  have hD : 0 < 2 * a + b := by positivity
  obtain ⟨t1, t2, t3, t4, t5⟩ := fig7s_turns a b ha hb
  have hba : 0 < b - a := by linarith
  have hnum : a ^ 3 * (a - b) * (a + 2 * b) / (b * (2 * a + b) ^ 2) ≠ 0 := by
    have : a ^ 3 * (a - b) * (a + 2 * b) / (b * (2 * a + b) ^ 2) = -((b - a) * (a ^ 3 * (a + 2 * b) / (b * (2 * a + b) ^ 2))) := by
      field_simp; ring
    rw [this]; have : 0 < (b - a) * (a ^ 3 * (a + 2 * b) / (b * (2 * a + b) ^ 2)) := by positivity
    linarith
  refine ⟨fig7s_convex a b ha hb hab.ne, (((sB0 a b).1 + (sZp a b).1 + sZ.1 + (sL1 a).1) / 4,
    ((sB0 a b).2 + (sZp a b).2 + sZ.2 + (sL1 a).2) / 4), ?_, ?_⟩
  · refine ⟨?_, 1 / 4, 1 / 4, 1 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    · rw [t2]; exact hnum
    · ext <;> simp <;> ring
  · refine ⟨?_, a * (b - a) / (2 * b * (2 * a + b)), (a ^ 2 + 2 * a * b + 3 * b ^ 2) / (4 * b * (2 * a + b)),
      (a ^ 2 + 4 * a * b + b ^ 2) / (4 * b * (2 * a + b)), ?_, ?_, ?_, ?_, ?_⟩
    · rw [t5]; exact (mul_pos ha hb).ne'
    · positivity
    · positivity
    · positivity
    · field_simp; ring
    · refine Prod.ext ?_ ?_ <;>
      · simp only [sAp, sL1, sZ, sB0, sZp, csq]; field_simp; ring
end S

/-! ## Concrete certificates: tile `(3, 5, 7)` (`c^2 = 49 = 9 + 15 + 25`) -/

theorem csq_357 : csq 3 5 = 49 ∧ csq 5 3 = 49 := by unfold csq; norm_num

/-- **(B2) FAILURE CERTIFICATE, fifth picture.**  Tile `(3,5,7)` with `alpha` opposite 3 (`a = 3`, `b = 5`, `alpha = arccos(13/14) = 21.79 degrees < 30`):
`BL = (0, 9)`, `M = (0, 125/3) = (125/27) BL` (`|ZM| / |ZBL| = (5/3)^3 = 125/27 > 1`, `M` is 4.63 times farther than the vertex `BL`), the trapezoid is convex and
`q = (-17/2, 8/3)` is an interior point of the trapezoid (weights `1/4`) and of the tile `Z M R2` (weights `49/125, 67/250, 17/50`). -/
theorem fig7e_fail_tile357 :
    eBL 3 = (0, 9) ∧ eM 3 5 = (0, 125 / 3) ∧ eR2 5 = (-25, -25) ∧ eBR 3 5 = (-9, -15) ∧ eA 3 5 = (15, 0) ∧
    eM 3 5 = ((125 / 27) * (eBL 3).1, (125 / 27) * (eBL 3).2) ∧ (5 / 3 : ℚ) ^ 3 = 125 / 27 ∧
    dsq 1 eZ (eBL 3) = 9 ^ 2 ∧ dsq 1 eZ (eM 3 5) = (125 / 3) ^ 2 ∧
    ConvQuad (eBL 3) (eM 3 5) (eR2 5) (eBR 3 5) ∧
    IntQuad (eBL 3) (eM 3 5) (eR2 5) (eBR 3 5) (-17 / 2, 8 / 3) ∧ IntTri eZ (eM 3 5) (eR2 5) (-17 / 2, 8 / 3) := by
  have p1 : eBL 3 = (0, 9) := by simp only [eBL]; norm_num
  have p2 : eM 3 5 = (0, 125 / 3) := by simp only [eM]; norm_num
  have p3 : eR2 5 = (-25, -25) := by simp only [eR2]; norm_num
  have p4 : eBR 3 5 = (-9, -15) := by simp only [eBR]; norm_num
  have p5 : eA 3 5 = (15, 0) := by simp only [eA]; norm_num
  refine ⟨p1, p2, p3, p4, p5, ?_, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · rw [p2, p1]; norm_num
  · rw [p1]; simp only [dsq, qf, eZ]; norm_num
  · rw [p2]; simp only [dsq, qf, eZ]; norm_num
  · exact fig7e_convex 3 5 (by norm_num) (by norm_num) (by norm_num)
  · rw [p1, p2, p3, p4]
    refine ⟨?_, 1 / 4, 1 / 4, 1 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    · simp only [cross3]; norm_num
    · norm_num
  · rw [p2, p3]
    refine ⟨?_, 49 / 125, 67 / 250, 17 / 50, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    · simp only [cross3, eZ]; norm_num
    · simp only [eZ]; norm_num

/-- The same tile with the roles exchanged (`alpha` opposite 5: `a = 5`, `b = 3`, `alpha = 38.21 degrees >= 30`): the fifth picture closes,
`M = (27/125) BL` with `|ZM| / |ZBL| = (3/5)^3 = 27/125 < 1`. -/
theorem fig7e_closes_tile537 :
    eBL 5 = (0, 25) ∧ eM 5 3 = (0, 27 / 5) ∧ eM 5 3 = ((27 / 125) * (eBL 5).1, (27 / 125) * (eBL 5).2) ∧
    (∃ s : ℚ, 0 ≤ s ∧ s ≤ 1 ∧ eM 5 3 = (s * (eBL 5).1, s * (eBL 5).2)) ∧ ConvQuad (eBL 5) (eM 5 3) (eR2 3) (eBR 5 3) := by
  have p1 : eBL 5 = (0, 25) := by simp only [eBL]; norm_num
  have p2 : eM 5 3 = (0, 27 / 5) := by simp only [eM]; norm_num
  have hM : eM 5 3 = ((27 / 125) * (eBL 5).1, (27 / 125) * (eBL 5).2) := by rw [p2, p1]; norm_num
  exact ⟨p1, p2, hM, ⟨27 / 125, by norm_num, by norm_num, hM⟩, fig7e_convex 5 3 (by norm_num) (by norm_num) (by norm_num)⟩

/-- **(B2) FAILURE CERTIFICATE, second picture.**  Tile `(3,5,7)`, `alpha` opposite 3 (`a = 3`, `b = 5`): `zeta = -2/11`, `Z' = (6/11, 6/11)`, `B0 = (6/11, 147/55)`;
`L1 = (0,3)` lies beyond `B0` on the ray `ap -> L1` (`ap = (5,0)`), the trapezoid `B0 Z' Z L1` is convex, and `q = (3/11, 171/110)` is an interior point of the
trapezoid (weights `1/4`) and of the tile `ap L1 Z` (weights `3/55, 57/110, 47/110`). -/
theorem fig7s_fail_tile357 :
    sZp 3 5 = (6 / 11, 6 / 11) ∧ sB0 3 5 = (6 / 11, 147 / 55) ∧ sL1 3 = (0, 3) ∧ sAp 5 = (5, 0) ∧
    ConvQuad (sB0 3 5) (sZp 3 5) sZ (sL1 3) ∧
    IntQuad (sB0 3 5) (sZp 3 5) sZ (sL1 3) (3 / 11, 171 / 110) ∧ IntTri (sAp 5) (sL1 3) sZ (3 / 11, 171 / 110) := by
  have p1 : sZp 3 5 = (6 / 11, 6 / 11) := by simp only [sZp]; norm_num
  have p2 : sB0 3 5 = (6 / 11, 147 / 55) := by simp only [sB0, csq]; norm_num
  have p3 : sL1 3 = (0, 3) := rfl
  have p4 : sAp 5 = (5, 0) := rfl
  refine ⟨p1, p2, p3, p4, fig7s_convex 3 5 (by norm_num) (by norm_num) (by norm_num), ?_, ?_⟩
  · rw [p1, p2, p3]
    refine ⟨?_, 1 / 4, 1 / 4, 1 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    · simp only [cross3, sZ]; norm_num
    · simp only [sZ]; norm_num
  · rw [p3, p4]
    refine ⟨?_, 3 / 55, 57 / 110, 47 / 110, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    · simp only [cross3, sZ]; norm_num
    · simp only [sZ]; norm_num

/-- Second picture closes for the exchanged labelling `a = 5`, `b = 3`: `zeta = 2/13`, `L1` is on the segment `ap B0`. -/
theorem fig7s_closes_tile537 :
    (∃ τ : ℚ, 0 ≤ τ ∧ τ ≤ 1 ∧ sL1 5 = ((sAp 3).1 + τ * ((sB0 5 3).1 - (sAp 3).1), (sAp 3).2 + τ * ((sB0 5 3).2 - (sAp 3).2))) ∧
    ConvQuad (sB0 5 3) (sZp 5 3) sZ (sL1 5) :=
  ⟨(fig7s_L1_on_segment_iff 5 3 (by norm_num) (by norm_num)).mpr (by norm_num),
    fig7s_convex 5 3 (by norm_num) (by norm_num) (by norm_num)⟩

end Erdos634.L95C.Fig7

#print axioms Erdos634.L95C.Fig7.fig7e_tiles
#print axioms Erdos634.L95C.Fig7.fig7e_M_on_segment_iff
#print axioms Erdos634.L95C.Fig7.fig7e_overlap_of_lt
#print axioms Erdos634.L95C.Fig7.fig7s_tiles
#print axioms Erdos634.L95C.Fig7.fig7s_L1_on_segment_iff
#print axioms Erdos634.L95C.Fig7.fig7s_overlap_of_lt
#print axioms Erdos634.L95C.Fig7.fig7e_fail_tile357
#print axioms Erdos634.L95C.Fig7.fig7s_fail_tile357
