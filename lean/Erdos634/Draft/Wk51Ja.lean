import Erdos634.Draft.Wk51I

/-!
# Wk51Ja: the real-number estimate behind `Tin_near`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
With `c = cos gamma`, `s = sin gamma`, `b = l (s + 2 |c|)`, `tau = b - 2 l c`, `X' = X - j l c`, `Y' = Y - j l s`: the four strict inequalities of `Tin_iff` give
`-l < X' < 5 l` and `0 < Y' < l`, hence `X'^2 + Y'^2 <= (6 l)^2`.
-/

namespace Erdos634.Draft.Wk51

theorem tin_arith (ℓ s c X Y j : ℝ) (hℓ : 0 < ℓ) (hs : 0 < s) (hs1 : s ≤ 1) (hc1 : |c| ≤ 1)
    (ha : 0 < s * (X - j * ℓ * c) - c * (Y - j * (ℓ * s)))
    (hb : Y < (j + 1) * (ℓ * s))
    (hc : 0 < -(ℓ * s) * (X - ((j + 1) * ℓ * c + (ℓ * (s + 2 * |c|) - 2 * ℓ * c))) - ℓ * c * (Y - (j + 1) * (ℓ * s)))
    (hd : j * (ℓ * s) < Y) :
    (X - j * ℓ * c) ^ 2 + (Y - j * (ℓ * s)) ^ 2 ≤ (6 * ℓ) ^ 2 := by
  have hh : 0 < ℓ * s := mul_pos hℓ hs
  have hab : 0 ≤ |c| := abs_nonneg c
  have hY1 : 0 < Y - j * (ℓ * s) := by linarith
  have hY2 : Y - j * (ℓ * s) < ℓ * s := by linarith
  have w0 : 0 < (j + 1) * (ℓ * s) - Y := by linarith
  have w1 : (j + 1) * (ℓ * s) - Y < ℓ * s := by linarith
  have hcn : 0 ≤ c + |c| := by linarith [neg_abs_le c]
  have hcp : 0 ≤ |c| - c := by linarith [le_abs_self c]
  have hX1 : -ℓ < X - j * ℓ * c := by
    have h1 : c * (Y - j * (ℓ * s)) ≥ -|c| * (ℓ * s) := by
      nlinarith [mul_nonneg hcn hY1.le, mul_nonneg hab (sub_nonneg.mpr hY2.le)]
    have h2 : s * (X - j * ℓ * c) > -|c| * (ℓ * s) := by linarith
    have h3 : s * (X - j * ℓ * c + |c| * ℓ) > 0 := by nlinarith
    have h4 : 0 < X - j * ℓ * c + |c| * ℓ := by
      by_contra hneg
      push Not at hneg
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hc1 hℓ.le]
  have hX2 : X - j * ℓ * c < 5 * ℓ := by
    have h1 : c * (Y - (j + 1) * (ℓ * s)) ≥ -|c| * (ℓ * s) := by
      nlinarith [mul_nonneg hab (sub_nonneg.mpr w1.le), mul_nonneg hcp w0.le]
    have h2 : -(ℓ * s) * (X - ((j + 1) * ℓ * c + (ℓ * (s + 2 * |c|) - 2 * ℓ * c))) > -|c| * (ℓ * s) * ℓ := by nlinarith
    have h3 : (ℓ * s) * (X - ((j + 1) * ℓ * c + (ℓ * (s + 2 * |c|) - 2 * ℓ * c)) - |c| * ℓ) < 0 := by nlinarith
    have h4 : X - ((j + 1) * ℓ * c + (ℓ * (s + 2 * |c|) - 2 * ℓ * c)) - |c| * ℓ < 0 := by
      by_contra hneg
      push Not at hneg
      nlinarith
    nlinarith [le_abs_self c, neg_abs_le c, mul_le_mul_of_nonneg_right hc1 hℓ.le, mul_le_mul_of_nonneg_right hs1 hℓ.le]
  have e1 : 0 < X - j * ℓ * c + ℓ := by linarith
  have e2 : 0 < 5 * ℓ - (X - j * ℓ * c) := by linarith
  have hy1 : Y - j * (ℓ * s) < ℓ := by nlinarith
  have hx2 : (X - j * ℓ * c) ^ 2 ≤ 25 * ℓ ^ 2 := by nlinarith [mul_pos e1 e2, mul_pos hℓ e2]
  have hy2 : (Y - j * (ℓ * s)) ^ 2 ≤ ℓ ^ 2 := by nlinarith [mul_pos hY1 (sub_pos.mpr hy1)]
  nlinarith

end Erdos634.Draft.Wk51
