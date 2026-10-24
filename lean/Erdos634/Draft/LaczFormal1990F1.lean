import Mathlib

/-!
# Laczkovich 1990, Lemma 3 geometry (blocker B1), part F1: vertical sections of a triangle, pure real arithmetic

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 3 and Theorem 2; DCG 48 (2012), Lemma 3.9).
Formalization debt, not progress on the /goal outcomes.

A triangle with vertices `(p0,q0), (p1,q1), (p2,q2)`, `p0 ≤ p1 ≤ p2`, `Dd ≠ 0` has barycentric coordinates
`N_i / Dd`.  For an abscissa `x` with `p0 < x < p2`, `x ≠ p1`, the vertical section `{y | (x,y) in triangle}` is a closed
interval `[lo, hi]` (`sec_exists`), strictly positive barycentric coordinates in the open interval, and its length is
the "tent function" `tent`.  No geometry appears: only the three affine functions `N_i`.
-/

namespace Erdos634.Laczkovich.L1990F1

/-- twice the signed area. -/
def Dd (p0 p1 p2 q0 q1 q2 : ℝ) : ℝ := (p1 - p0) * (q2 - q0) - (p2 - p0) * (q1 - q0)
/-- numerator of the barycentric coordinate of vertex 0. -/
def N0 (p0 p1 p2 q0 q1 q2 x y : ℝ) : ℝ := (p1 - x) * (q2 - y) - (p2 - x) * (q1 - y)
/-- numerator of the barycentric coordinate of vertex 1. -/
def N1 (p0 p1 p2 q0 q1 q2 x y : ℝ) : ℝ := (p2 - x) * (q0 - y) - (p0 - x) * (q2 - y)
/-- numerator of the barycentric coordinate of vertex 2. -/
def N2 (p0 p1 p2 q0 q1 q2 x y : ℝ) : ℝ := (p0 - x) * (q1 - y) - (p1 - x) * (q0 - y)

/-- the point `(x,y)` lies in the triangle (all barycentric coordinates `≥ 0`). -/
def InT (p0 p1 p2 q0 q1 q2 x y : ℝ) : Prop :=
  0 ≤ N0 p0 p1 p2 q0 q1 q2 x y / Dd p0 p1 p2 q0 q1 q2 ∧ 0 ≤ N1 p0 p1 p2 q0 q1 q2 x y / Dd p0 p1 p2 q0 q1 q2 ∧
    0 ≤ N2 p0 p1 p2 q0 q1 q2 x y / Dd p0 p1 p2 q0 q1 q2

/-- all barycentric coordinates `> 0`. -/
def SInT (p0 p1 p2 q0 q1 q2 x y : ℝ) : Prop :=
  0 < N0 p0 p1 p2 q0 q1 q2 x y / Dd p0 p1 p2 q0 q1 q2 ∧ 0 < N1 p0 p1 p2 q0 q1 q2 x y / Dd p0 p1 p2 q0 q1 q2 ∧
    0 < N2 p0 p1 p2 q0 q1 q2 x y / Dd p0 p1 p2 q0 q1 q2

/-- the tent function: length of the section. -/
noncomputable def tent (p0 p1 p2 h x : ℝ) : ℝ :=
  if x < p1 then h * (x - p0) / (p1 - p0) else h * (p2 - x) / (p2 - p1)

theorem N_sum (p0 p1 p2 q0 q1 q2 x y : ℝ) :
    N0 p0 p1 p2 q0 q1 q2 x y + N1 p0 p1 p2 q0 q1 q2 x y + N2 p0 p1 p2 q0 q1 q2 x y = Dd p0 p1 p2 q0 q1 q2 := by
  unfold N0 N1 N2 Dd; ring

theorem N_x (p0 p1 p2 q0 q1 q2 x y : ℝ) :
    N0 p0 p1 p2 q0 q1 q2 x y * p0 + N1 p0 p1 p2 q0 q1 q2 x y * p1 + N2 p0 p1 p2 q0 q1 q2 x y * p2
      = x * Dd p0 p1 p2 q0 q1 q2 := by
  unfold N0 N1 N2 Dd; ring

theorem N_y (p0 p1 p2 q0 q1 q2 x y : ℝ) :
    N0 p0 p1 p2 q0 q1 q2 x y * q0 + N1 p0 p1 p2 q0 q1 q2 x y * q1 + N2 p0 p1 p2 q0 q1 q2 x y * q2
      = y * Dd p0 p1 p2 q0 q1 q2 := by
  unfold N0 N1 N2 Dd; ring

theorem inT_iff_pos {p0 p1 p2 q0 q1 q2 x y : ℝ} (hD : 0 < Dd p0 p1 p2 q0 q1 q2) :
    InT p0 p1 p2 q0 q1 q2 x y ↔
      0 ≤ N0 p0 p1 p2 q0 q1 q2 x y ∧ 0 ≤ N1 p0 p1 p2 q0 q1 q2 x y ∧ 0 ≤ N2 p0 p1 p2 q0 q1 q2 x y := by
  unfold InT
  simp only [le_div_iff₀ hD, zero_mul]

theorem sinT_iff_pos {p0 p1 p2 q0 q1 q2 x y : ℝ} (hD : 0 < Dd p0 p1 p2 q0 q1 q2) :
    SInT p0 p1 p2 q0 q1 q2 x y ↔
      0 < N0 p0 p1 p2 q0 q1 q2 x y ∧ 0 < N1 p0 p1 p2 q0 q1 q2 x y ∧ 0 < N2 p0 p1 p2 q0 q1 q2 x y := by
  unfold SInT
  simp only [lt_div_iff₀ hD, zero_mul]

/-- membership forces `p0 ≤ x ≤ p2` (for `p0 ≤ p1 ≤ p2`). -/
theorem inT_range {p0 p1 p2 q0 q1 q2 x y : ℝ} (h01 : p0 ≤ p1) (h12 : p1 ≤ p2)
    (hD : Dd p0 p1 p2 q0 q1 q2 ≠ 0) (h : InT p0 p1 p2 q0 q1 q2 x y) : p0 ≤ x ∧ x ≤ p2 := by
  obtain ⟨a0, a1, a2⟩ := h
  have hs : N0 p0 p1 p2 q0 q1 q2 x y / Dd p0 p1 p2 q0 q1 q2 + N1 p0 p1 p2 q0 q1 q2 x y / Dd p0 p1 p2 q0 q1 q2
      + N2 p0 p1 p2 q0 q1 q2 x y / Dd p0 p1 p2 q0 q1 q2 = 1 := by
    rw [← add_div, ← add_div, N_sum, div_self hD]
  have hx : N0 p0 p1 p2 q0 q1 q2 x y / Dd p0 p1 p2 q0 q1 q2 * p0 + N1 p0 p1 p2 q0 q1 q2 x y / Dd p0 p1 p2 q0 q1 q2 * p1
      + N2 p0 p1 p2 q0 q1 q2 x y / Dd p0 p1 p2 q0 q1 q2 * p2 = x := by
    have h := N_x p0 p1 p2 q0 q1 q2 x y
    field_simp
    linarith
  generalize N0 p0 p1 p2 q0 q1 q2 x y / Dd p0 p1 p2 q0 q1 q2 = w0 at *
  generalize N1 p0 p1 p2 q0 q1 q2 x y / Dd p0 p1 p2 q0 q1 q2 = w1 at *
  generalize N2 p0 p1 p2 q0 q1 q2 x y / Dd p0 p1 p2 q0 q1 q2 = w2 at *
  have hw0 : w0 = 1 - w1 - w2 := by linarith
  have e1 : x - p0 = w1 * (p1 - p0) + w2 * (p2 - p0) := by rw [← hx, hw0]; ring
  have e2 : p2 - x = w0 * (p2 - p0) + w1 * (p2 - p1) := by
    have : w2 = 1 - w0 - w1 := by linarith
    rw [← hx, this]; ring
  constructor
  · nlinarith [mul_nonneg a1 (sub_nonneg.2 h01), mul_nonneg a2 (sub_nonneg.2 (h01.trans h12))]
  · nlinarith [mul_nonneg a0 (sub_nonneg.2 (h01.trans h12)), mul_nonneg a1 (sub_nonneg.2 h12)]

/-! ### The case `Dd > 0` -/

theorem sec_pos_left {p0 p1 p2 q0 q1 q2 x : ℝ} (h12 : p1 ≤ p2) (hD : 0 < Dd p0 p1 p2 q0 q1 q2)
    (hx0 : p0 < x) (hx1 : x < p1) :
    ∃ lo hi : ℝ, lo < hi ∧ (∀ y, InT p0 p1 p2 q0 q1 q2 x y ↔ lo ≤ y ∧ y ≤ hi) ∧
      (∀ y, lo < y → y < hi → SInT p0 p1 p2 q0 q1 q2 x y) ∧
      hi - lo = tent p0 p1 p2 (Dd p0 p1 p2 q0 q1 q2 / (p2 - p0)) x := by
  have hp01 : 0 < p1 - p0 := by linarith
  have hp02 : 0 < p2 - p0 := by linarith
  have hx0' : 0 < x - p0 := by linarith
  have hx1' : 0 < p1 - x := by linarith
  have hp12 : 0 ≤ p2 - p1 := by linarith
  refine ⟨q0 + (q1 - q0) * (x - p0) / (p1 - p0), q0 + (q2 - q0) * (x - p0) / (p2 - p0), ?_, ?_, ?_, ?_⟩
  · have hlen : q0 + (q2 - q0) * (x - p0) / (p2 - p0) - (q0 + (q1 - q0) * (x - p0) / (p1 - p0))
        = Dd p0 p1 p2 q0 q1 q2 / (p2 - p0) * (x - p0) / (p1 - p0) := by
      unfold Dd; field_simp; ring
    have : 0 < Dd p0 p1 p2 q0 q1 q2 / (p2 - p0) * (x - p0) / (p1 - p0) := by positivity
    linarith
  · intro y
    rw [inT_iff_pos hD]
    have e2 : N2 p0 p1 p2 q0 q1 q2 x y = (p1 - p0) * (y - (q0 + (q1 - q0) * (x - p0) / (p1 - p0))) := by
      unfold N2; field_simp; ring
    have e1 : N1 p0 p1 p2 q0 q1 q2 x y = (p2 - p0) * ((q0 + (q2 - q0) * (x - p0) / (p2 - p0)) - y) := by
      unfold N1; field_simp; ring
    have e0 : N0 p0 p1 p2 q0 q1 q2 x y = Dd p0 p1 p2 q0 q1 q2 * (p1 - x) / (p1 - p0)
        + (p2 - p1) * (y - (q0 + (q1 - q0) * (x - p0) / (p1 - p0))) := by
      unfold N0 Dd; field_simp; ring
    rw [e0, e1, e2]
    have hDx : 0 < Dd p0 p1 p2 q0 q1 q2 * (p1 - x) / (p1 - p0) := by positivity
    constructor
    · rintro ⟨_, a1, a2⟩
      constructor
      · by_contra h; push_neg at h; nlinarith
      · by_contra h; push_neg at h; nlinarith
    · rintro ⟨b1, b2⟩
      refine ⟨?_, ?_, ?_⟩
      · nlinarith [mul_nonneg hp12 (sub_nonneg.2 b1)]
      · nlinarith
      · nlinarith
  · intro y hy1 hy2
    rw [sinT_iff_pos hD]
    have e2 : N2 p0 p1 p2 q0 q1 q2 x y = (p1 - p0) * (y - (q0 + (q1 - q0) * (x - p0) / (p1 - p0))) := by
      unfold N2; field_simp; ring
    have e1 : N1 p0 p1 p2 q0 q1 q2 x y = (p2 - p0) * ((q0 + (q2 - q0) * (x - p0) / (p2 - p0)) - y) := by
      unfold N1; field_simp; ring
    have e0 : N0 p0 p1 p2 q0 q1 q2 x y = Dd p0 p1 p2 q0 q1 q2 * (p1 - x) / (p1 - p0)
        + (p2 - p1) * (y - (q0 + (q1 - q0) * (x - p0) / (p1 - p0))) := by
      unfold N0 Dd; field_simp; ring
    rw [e0, e1, e2]
    have hDx : 0 < Dd p0 p1 p2 q0 q1 q2 * (p1 - x) / (p1 - p0) := by positivity
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [mul_nonneg hp12 (sub_nonneg.2 hy1.le)]
    · nlinarith
    · nlinarith
  · unfold tent
    rw [if_pos hx1]
    unfold Dd; field_simp; ring

theorem sec_pos_right {p0 p1 p2 q0 q1 q2 x : ℝ} (h01 : p0 ≤ p1) (hD : 0 < Dd p0 p1 p2 q0 q1 q2)
    (hx1 : p1 < x) (hx2 : x < p2) :
    ∃ lo hi : ℝ, lo < hi ∧ (∀ y, InT p0 p1 p2 q0 q1 q2 x y ↔ lo ≤ y ∧ y ≤ hi) ∧
      (∀ y, lo < y → y < hi → SInT p0 p1 p2 q0 q1 q2 x y) ∧
      hi - lo = tent p0 p1 p2 (Dd p0 p1 p2 q0 q1 q2 / (p2 - p0)) x := by
  have hp12 : 0 < p2 - p1 := by linarith
  have hp02 : 0 < p2 - p0 := by linarith
  have hx1' : 0 < x - p1 := by linarith
  have hx2' : 0 < p2 - x := by linarith
  have hp01 : 0 ≤ p1 - p0 := by linarith
  refine ⟨q1 + (q2 - q1) * (x - p1) / (p2 - p1), q0 + (q2 - q0) * (x - p0) / (p2 - p0), ?_, ?_, ?_, ?_⟩
  · have hlen : q0 + (q2 - q0) * (x - p0) / (p2 - p0) - (q1 + (q2 - q1) * (x - p1) / (p2 - p1))
        = Dd p0 p1 p2 q0 q1 q2 / (p2 - p0) * (p2 - x) / (p2 - p1) := by
      unfold Dd; field_simp; ring
    have : 0 < Dd p0 p1 p2 q0 q1 q2 / (p2 - p0) * (p2 - x) / (p2 - p1) := by positivity
    linarith
  · intro y
    rw [inT_iff_pos hD]
    have e0 : N0 p0 p1 p2 q0 q1 q2 x y = (p2 - p1) * (y - (q1 + (q2 - q1) * (x - p1) / (p2 - p1))) := by
      unfold N0; field_simp; ring
    have e1 : N1 p0 p1 p2 q0 q1 q2 x y = (p2 - p0) * ((q0 + (q2 - q0) * (x - p0) / (p2 - p0)) - y) := by
      unfold N1; field_simp; ring
    have e2 : N2 p0 p1 p2 q0 q1 q2 x y = Dd p0 p1 p2 q0 q1 q2 * (x - p1) / (p2 - p1)
        + (p1 - p0) * (y - (q1 + (q2 - q1) * (x - p1) / (p2 - p1))) := by
      unfold N2 Dd; field_simp; ring
    rw [e0, e1, e2]
    have hDx : 0 < Dd p0 p1 p2 q0 q1 q2 * (x - p1) / (p2 - p1) := by positivity
    constructor
    · rintro ⟨a0, a1, _⟩
      constructor
      · by_contra h; push_neg at h; nlinarith
      · by_contra h; push_neg at h; nlinarith
    · rintro ⟨b1, b2⟩
      refine ⟨?_, ?_, ?_⟩
      · nlinarith
      · nlinarith
      · nlinarith [mul_nonneg hp01 (sub_nonneg.2 b1)]
  · intro y hy1 hy2
    rw [sinT_iff_pos hD]
    have e0 : N0 p0 p1 p2 q0 q1 q2 x y = (p2 - p1) * (y - (q1 + (q2 - q1) * (x - p1) / (p2 - p1))) := by
      unfold N0; field_simp; ring
    have e1 : N1 p0 p1 p2 q0 q1 q2 x y = (p2 - p0) * ((q0 + (q2 - q0) * (x - p0) / (p2 - p0)) - y) := by
      unfold N1; field_simp; ring
    have e2 : N2 p0 p1 p2 q0 q1 q2 x y = Dd p0 p1 p2 q0 q1 q2 * (x - p1) / (p2 - p1)
        + (p1 - p0) * (y - (q1 + (q2 - q1) * (x - p1) / (p2 - p1))) := by
      unfold N2 Dd; field_simp; ring
    rw [e0, e1, e2]
    have hDx : 0 < Dd p0 p1 p2 q0 q1 q2 * (x - p1) / (p2 - p1) := by positivity
    refine ⟨?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith [mul_nonneg hp01 (sub_nonneg.2 hy1.le)]
  · unfold tent
    rw [if_neg (not_lt.2 hx1.le)]
    unfold Dd; field_simp; ring

theorem sec_pos {p0 p1 p2 q0 q1 q2 x : ℝ} (h01 : p0 ≤ p1) (h12 : p1 ≤ p2)
    (hD : 0 < Dd p0 p1 p2 q0 q1 q2) (hx0 : p0 < x) (hx2 : x < p2) (hx1 : x ≠ p1) :
    ∃ lo hi : ℝ, lo < hi ∧ (∀ y, InT p0 p1 p2 q0 q1 q2 x y ↔ lo ≤ y ∧ y ≤ hi) ∧
      (∀ y, lo < y → y < hi → SInT p0 p1 p2 q0 q1 q2 x y) ∧
      hi - lo = tent p0 p1 p2 (Dd p0 p1 p2 q0 q1 q2 / (p2 - p0)) x := by
  rcases lt_or_gt_of_ne hx1 with h | h
  · exact sec_pos_left h12 hD hx0 h
  · exact sec_pos_right h01 hD h hx2

/-! ### The case `Dd < 0`, by reflection `q ↦ -q`, `y ↦ -y` -/

theorem Dd_neg (p0 p1 p2 q0 q1 q2 : ℝ) :
    Dd p0 p1 p2 (-q0) (-q1) (-q2) = - Dd p0 p1 p2 q0 q1 q2 := by unfold Dd; ring

theorem N0_neg (p0 p1 p2 q0 q1 q2 x y : ℝ) :
    N0 p0 p1 p2 (-q0) (-q1) (-q2) x (-y) = - N0 p0 p1 p2 q0 q1 q2 x y := by unfold N0; ring
theorem N1_neg (p0 p1 p2 q0 q1 q2 x y : ℝ) :
    N1 p0 p1 p2 (-q0) (-q1) (-q2) x (-y) = - N1 p0 p1 p2 q0 q1 q2 x y := by unfold N1; ring
theorem N2_neg (p0 p1 p2 q0 q1 q2 x y : ℝ) :
    N2 p0 p1 p2 (-q0) (-q1) (-q2) x (-y) = - N2 p0 p1 p2 q0 q1 q2 x y := by unfold N2; ring

theorem inT_neg (p0 p1 p2 q0 q1 q2 x y : ℝ) :
    InT p0 p1 p2 (-q0) (-q1) (-q2) x (-y) ↔ InT p0 p1 p2 q0 q1 q2 x y := by
  unfold InT
  rw [Dd_neg, N0_neg, N1_neg, N2_neg, neg_div_neg_eq, neg_div_neg_eq, neg_div_neg_eq]

theorem sinT_neg (p0 p1 p2 q0 q1 q2 x y : ℝ) :
    SInT p0 p1 p2 (-q0) (-q1) (-q2) x (-y) ↔ SInT p0 p1 p2 q0 q1 q2 x y := by
  unfold SInT
  rw [Dd_neg, N0_neg, N1_neg, N2_neg, neg_div_neg_eq, neg_div_neg_eq, neg_div_neg_eq]

/-- **Vertical section of a sorted nondegenerate triangle.**  For `p0 < x < p2`, `x ≠ p1`, the section is the closed
interval `[lo, hi]` of length `tent p0 p1 p2 (|Dd|/(p2-p0)) x`, and the open interval lies in the open triangle. -/
theorem sec_exists {p0 p1 p2 q0 q1 q2 x : ℝ} (h01 : p0 ≤ p1) (h12 : p1 ≤ p2)
    (hD : Dd p0 p1 p2 q0 q1 q2 ≠ 0) (hx0 : p0 < x) (hx2 : x < p2) (hx1 : x ≠ p1) :
    ∃ lo hi : ℝ, lo < hi ∧ (∀ y, InT p0 p1 p2 q0 q1 q2 x y ↔ lo ≤ y ∧ y ≤ hi) ∧
      (∀ y, lo < y → y < hi → SInT p0 p1 p2 q0 q1 q2 x y) ∧
      hi - lo = tent p0 p1 p2 (|Dd p0 p1 p2 q0 q1 q2| / (p2 - p0)) x := by
  rcases lt_or_gt_of_ne hD with hneg | hpos
  · have hD' : 0 < Dd p0 p1 p2 (-q0) (-q1) (-q2) := by rw [Dd_neg]; linarith
    obtain ⟨lo, hi, hlt, hiff, hstr, hlen⟩ := sec_pos h01 h12 hD' hx0 hx2 hx1
    refine ⟨-hi, -lo, by linarith, ?_, ?_, ?_⟩
    · intro y
      rw [← inT_neg, hiff]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    · intro y h1 h2
      rw [← sinT_neg]; exact hstr _ (by linarith) (by linarith)
    · rw [Dd_neg] at hlen
      rw [abs_of_neg hneg]
      have : -lo - -hi = hi - lo := by ring
      rw [this, hlen]
  · obtain ⟨lo, hi, hlt, hiff, hstr, hlen⟩ := sec_pos h01 h12 hpos hx0 hx2 hx1
    refine ⟨lo, hi, hlt, hiff, hstr, ?_⟩
    rw [abs_of_pos hpos]; exact hlen

/-- outside `[p0, p2]` the section is empty. -/
theorem sec_empty {p0 p1 p2 q0 q1 q2 x : ℝ} (h01 : p0 ≤ p1) (h12 : p1 ≤ p2)
    (hD : Dd p0 p1 p2 q0 q1 q2 ≠ 0) (hx : x < p0 ∨ p2 < x) (y : ℝ) :
    ¬ InT p0 p1 p2 q0 q1 q2 x y := fun h => by
  have := inT_range h01 h12 hD h
  rcases hx with hx | hx <;> linarith [this.1, this.2]

end Erdos634.Laczkovich.L1990F1
