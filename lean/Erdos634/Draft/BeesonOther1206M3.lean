import Mathlib
import Erdos634.Draft.BeesonOther1206K4

/-!
# Beeson TT-II (arXiv 1206.2230), Lemma 18 (equations (24), (26), (27)) and Lemma 20 (trigonometric identities)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.2230 Section 7.2-7.3, Lemmas 18, 20), Beeson-Rosu, Laczkovich, Zhang, Herdt, Rosu, Paliy.

* `tt2_l18_eqs`: from the cubics (21) and (23) of `lam`, and the hypothesis `Ind` (`1, lam, lam^2` independent over `Q`, which is what "Q(lam) has degree >= 3"
  means, and is the content of Lemma 14 transported by `Q(lam) = Q(a,b,c)`; that transport is NOT proved here), the two cubics are proportional:
  `(g+h) * A_i = p * B_i` for the constant, linear, quadratic coefficients.  After dividing by `N`, `(g+h)(mr - lf) = p(gl - hm)` is (24); the other two are
  (26), (27) in cross-multiplied form (so no "unless both vanish" caveat).  CONDITIONAL; NO WITNESS: an irrational-`s` tiling is not known (the only tilings with
  `3 alpha + 2 beta = pi`, 28 and 63, have rational `s`), so `Ind` is not shown satisfiable.
* Lemma 20 (printed: `alpha = 2 pi/7, beta = pi/14` or `alpha = 2 pi/9, beta = pi/6`).  The printed degree count takes `Q(s)` to be "the real subfield of `Q(e^{i alpha/2})`"
  but `s = 2 sin(alpha/2) = 2 cos(pi/2 - alpha/2)`.  With `s` of degree 3 the exact list (hand enumeration over `alpha = p pi/q`, `q < 400`, `alpha < pi/3`) is `alpha = pi/7`
  (`beta = 2 pi/7`) and `alpha = pi/9` (`beta = pi/3`).  Lean here: `l20_pi9_cubic` (`s = 2 sin(pi/18)` has the rational cubic `s^3 - 3 s + 1 = 0`) and
  `l20_printed_pi9` (`s' = 2 sin(pi/9)` satisfies `s'^3 - 3 s' + sqrt 3 = 0`, so `sqrt 3 in Q(s')` and the degree of `s'` over `Q` is even, hence not 3: the printed
  candidate `alpha = 2 pi/9` is inconsistent with the lemma's own degree count).
-/

namespace Erdos634.Draft.BeesonOther1206M3

theorem tt2_l18_eqs (a b c lam t : ℝ) (N p d e g m f h l r : ℕ) (ha : a ≠ 0) (hc : c ≠ 0) (hb : b = (t - 1) * c)
    (R1 : (p : ℝ) * a + d * b + e * c = lam * (a * t)) (R2 : (g : ℝ) * a + m * b + f * c = lam * b)
    (R3 : (h : ℝ) * a + l * b + r * c = lam * c) (hN : lam ^ 2 * t = N)
    (Ind : ∀ x y z : ℤ, (x : ℝ) + y * lam + z * lam ^ 2 = 0 → x = 0 ∧ y = 0 ∧ z = 0) :
    (((g : ℤ) + h) * (-(N : ℤ) * (m * r - l * f)) - p * (-(N : ℤ) * (g * l - h * m)) = 0) ∧
    (((g : ℤ) + h) * ((p * (m * r - f * l) - d * (g * r - f * h) + e * (g * l - m * h)) + N * (m + r)) - p * (-(N : ℤ) * h) = 0) ∧
    (((g : ℤ) + h) * (-(p : ℤ) * (m + r) + e * h + d * g - N) - p * (g * l - h * m + h * f - g * r) = 0) := by
  have e21 := Erdos634.Draft.BeesonOther1206K4.tt2_eq21 a b c lam t (N : ℝ) p d e g m f h l r ha R1 R2 R3 hN
  have e23 := Erdos634.Draft.BeesonOther1206K4.tt2_eq23 b c lam t (N : ℝ) g m f h l r a hc hb R2 R3 hN
  have key := Ind (((g : ℤ) + h) * (-(N : ℤ) * (m * r - l * f)) - p * (-(N : ℤ) * (g * l - h * m)))
    (((g : ℤ) + h) * ((p * (m * r - f * l) - d * (g * r - f * h) + e * (g * l - m * h)) + N * (m + r)) - p * (-(N : ℤ) * h))
    (((g : ℤ) + h) * (-(p : ℤ) * (m + r) + e * h + d * g - N) - p * (g * l - h * m + h * f - g * r)) (by
      push_cast
      linear_combination ((g : ℝ) + h) * e21 - (p : ℝ) * e23)
  exact ⟨key.1, key.2.1, key.2.2⟩

#print axioms tt2_l18_eqs

/-- Corrected Lemma 20, case `alpha = pi/9`: `s = 2 sin(alpha/2)` is a root of the rational cubic `x^3 - 3x + 1`. -/
theorem l20_pi9_cubic : (2 * Real.sin (Real.pi / 18)) ^ 3 - 3 * (2 * Real.sin (Real.pi / 18)) + 1 = 0 := by
  have h3 := Real.sin_three_mul (Real.pi / 18)
  rw [show 3 * (Real.pi / 18) = Real.pi / 6 by ring, Real.sin_pi_div_six] at h3
  nlinarith [h3]

/-- Printed candidate `alpha = 2 pi/9`: `s' = 2 sin(pi/9)` satisfies `s'^3 - 3 s' + sqrt 3 = 0` (so `sqrt 3 in Q(s')`, degree of `s'` even, not 3). -/
theorem l20_printed_pi9 : (2 * Real.sin (Real.pi / 9)) ^ 3 - 3 * (2 * Real.sin (Real.pi / 9)) + Real.sqrt 3 = 0 := by
  have h3 := Real.sin_three_mul (Real.pi / 9)
  rw [show 3 * (Real.pi / 9) = Real.pi / 3 by ring, Real.sin_pi_div_three] at h3
  nlinarith [h3]

#print axioms l20_pi9_cubic
#print axioms l20_printed_pi9

end Erdos634.Draft.BeesonOther1206M3
