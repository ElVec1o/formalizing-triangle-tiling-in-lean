import Mathlib
import Erdos634.Draft.BeesonOther1206H3

/-!
# Beeson TT-II (arXiv 1206.2230), Lemma 12: the algebra of the `d`-matrix eigenvector

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.2230 Section 7.2, Lemma 12 and its printed proof), Laczkovich, Zhang, Herdt, Rosu, Paliy.
Formalization debt.  Part of PROGRESS_LARGE5.md.

Rows 2 and 3 of the `d`-matrix equation: `g a + m b + f c = lam b`, `h a + l b + r c = lam c`.  The cofactor vector `(u,v,w)` of the printed proof
is the cross product of the two rows `(g, m - lam, f)`, `(h, l, r - lam)`.

* `tt2_l12_cross`: with no sign hypotheses, `(u,v,w)` is proportional to `(a,b,c)` (`a v = b u`, `a w = c u`, `b w = c v`).
* `tt2_l12_pos`: if `g > 0` and `h > 0` (and `f > 0`, all entries `>= 0`) then `u, v, w > 0`.
* PRINTED GAP (recorded, not patched): the printed proof derives `g != 0` and `h != 0` from "`f != 0` and not both `g, h` zero" (`g = 0 => h = 0`
  "since `f != 0`"); that implication is not justified by anything in the text.  And its final claim `u > 0` when only one of `g, h` is nonzero is FALSE:
  `tt2_l12_printed_u_counterexample` (g = 1, h = 0, f = 1, l = 0, m = 0, r = 1, lam = 1, a = c = 1, b = 2: both rows hold, `u = 0`).
-/

namespace Erdos634.Draft.BeesonOther1206K

theorem tt2_l12_cross (a b c lam g m f h l r : ℝ)
    (R2 : g * a + m * b + f * c = lam * b) (R3 : h * a + l * b + r * c = lam * c) :
    a * (h * f - g * (r - lam)) = b * ((m - lam) * (r - lam) - f * l) ∧
    a * (g * l - h * (m - lam)) = c * ((m - lam) * (r - lam) - f * l) ∧
    b * (g * l - h * (m - lam)) = c * (h * f - g * (r - lam)) := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination f * R3 - (r - lam) * R2
  · linear_combination (-(m - lam)) * R3 + l * R2
  · linear_combination g * R3 - h * R2

#print axioms tt2_l12_cross

theorem tt2_l12_pos (a b c lam g m f h l r : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hg : 0 < g) (hh : 0 < h) (hf : 0 < f) (hm : 0 ≤ m) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (R2 : g * a + m * b + f * c = lam * b) (R3 : h * a + l * b + r * c = lam * c) :
    0 < (m - lam) * (r - lam) - f * l ∧ 0 < h * f - g * (r - lam) ∧ 0 < g * l - h * (m - lam) := by
  have hrl : r < lam := by
    have : r * c < lam * c := by nlinarith [mul_pos hh ha, mul_nonneg hl hb.le]
    exact lt_of_mul_lt_mul_right this hc.le
  have hml : m < lam := by
    have : m * b < lam * b := by nlinarith [mul_pos hg ha, mul_pos hf hc]
    exact lt_of_mul_lt_mul_right this hb.le
  refine ⟨?_, ?_, ?_⟩
  · have h1 : f * c < (lam - m) * b := by nlinarith [mul_pos hg ha]
    have h2 : l * b < (lam - r) * c := by nlinarith [mul_pos hh ha]
    have h3 : f * c * (l * b) ≤ (lam - m) * b * (l * b) := by
      apply mul_le_mul_of_nonneg_right h1.le (mul_nonneg hl hb.le)
    have h4 : (lam - m) * b * (l * b) < (lam - m) * b * ((lam - r) * c) := by
      apply mul_lt_mul_of_pos_left h2 (mul_pos (by linarith) hb)
    have : 0 < ((m - lam) * (r - lam) - f * l) * (b * c) := by nlinarith
    by_contra hn
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) (mul_pos hb hc).le
    linarith
  · have := mul_pos hh hf
    nlinarith [mul_pos hg (sub_pos.2 hrl)]
  · have := mul_nonneg hg.le hl
    nlinarith [mul_pos hh (sub_pos.2 hml)]

#print axioms tt2_l12_pos

/-- The printed Lemma 12 proof's claim `u > 0` from "`g > 0` or `h > 0`" fails: `u = 0` here (both rows 2 and 3 hold). -/
theorem tt2_l12_printed_u_counterexample :
    (1 : ℝ) * 1 + 0 * 2 + 1 * 1 = 1 * 2 ∧ (0 : ℝ) * 1 + 0 * 2 + 1 * 1 = 1 * 1 ∧
      (0 - 1 : ℝ) * (1 - 1) - 1 * 0 = 0 := by norm_num

end Erdos634.Draft.BeesonOther1206K
