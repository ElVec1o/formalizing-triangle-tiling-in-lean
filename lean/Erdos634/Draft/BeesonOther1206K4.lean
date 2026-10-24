import Mathlib
import Erdos634.Draft.BeesonOther1206K

/-!
# Beeson TT-II (arXiv 1206.2230), Lemmas 15, 16, 18: the algebra after the `d`-matrix equation (18)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.2230 Section 7.2, Lemmas 14-18, equations (19)-(23)), Laczkovich, Zhang, Herdt, Rosu, Paliy.

Pure real algebra on the rows of (18):
`R1: p a + d b + e c = lam a t`, `R2: g a + m b + f c = lam b`, `R3: h a + l b + r c = lam c`, with `a = s c`, `b = (1 - s^2) c`, `t = 2 - s^2`.

* `tt2_l15_FHK`: the printed polynomials `F, H` vanish at `s`, and `K = s H - F` (exact identity, quotient `s`, no division), so
  `K(s) = (l+m) s^3 - (d+g+h) s^2 - (f+m+l+r-p) s + (d+e) = 0`, equation (20).
  PRINTED GAPS (recorded, not patched): (i) the tail of the Lemma 15 proof (leading coefficient of `K`) is cut off; (ii) "hence its degree over Q is 3" does not
  follow from a cubic relation (degree 2 is not excluded; `deg s >= 3` is the content of Lemma 14, whose printed proof ends "hence `s` is rational"
  after substituting `s^2 = linear`, a linear equation that could be `0 = 0`); (iii) Lemma 16 ("1, s, s^2 independent") is EXACTLY Lemma 14, see `tt2_l14_iff_l16`.
* `tt2_eq21`: equation (21), the cubic for `lam`, from `det = 0` and `lam^2 t = N`.
* `tt2_eq23`: equation (23), from `b/c = t - 1` and the eigenvector proportionality of `tt2_l12_cross`.
Equations (24)-(27) of Lemma 18 need "two cubics for `lam`, the second a multiple of the first" which uses `deg Q(lam) = 3` (Lemma 14): not derived here.
-/

namespace Erdos634.Draft.BeesonOther1206K4

theorem tt2_l15_FHK (s a b c lam t p d e g m f h l r : ℝ) (hc : c ≠ 0)
    (ha : a = s * c) (hb : b = (1 - s ^ 2) * c) (ht : t = 2 - s ^ 2)
    (R1 : p * a + d * b + e * c = lam * (a * t)) (R2 : g * a + m * b + f * c = lam * b)
    (R3 : h * a + l * b + r * c = lam * c) :
    (l * s ^ 5 - h * s ^ 4 - (3 * l + r) * s ^ 3 + (d + 2 * h) * s ^ 2 + (2 * l + 2 * r - p) * s - (e + d) = 0) ∧
    (l * s ^ 4 - h * s ^ 3 + (m - 2 * l - r) * s ^ 2 + (h - g) * s + l + r - m - f = 0) ∧
    ((l + m) * s ^ 3 - (d + g + h) * s ^ 2 - (f + m + l + r - p) * s + (d + e) = 0) := by
  subst ha hb ht
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hF : l * s ^ 5 - h * s ^ 4 - (3 * l + r) * s ^ 3 + (d + 2 * h) * s ^ 2 + (2 * l + 2 * r - p) * s - (e + d) = 0 := by
    apply mul_left_cancel₀ hc2
    linear_combination (-c) * R1 + (s * (2 - s ^ 2) * c) * R3 + 0 * R2
  have hH : l * s ^ 4 - h * s ^ 3 + (m - 2 * l - r) * s ^ 2 + (h - g) * s + l + r - m - f = 0 := by
    apply mul_left_cancel₀ hc2
    linear_combination (-c) * R2 + ((1 - s ^ 2) * c) * R3 + 0 * R1
  refine ⟨hF, hH, ?_⟩
  linear_combination s * hH - hF

#print axioms tt2_l15_FHK

/-- Lemma 14 and Lemma 16 are the same statement: with `a/c = s`, `b/c = 1 - s^2`, `a, b, c` are `Q`-independent iff `1, s, s^2` are. -/
theorem tt2_l14_iff_l16 (s a b c : ℝ) (hc : c ≠ 0) (ha : a = s * c) (hb : b = (1 - s ^ 2) * c) :
    (∀ n j k : ℤ, n * a + j * b + k * c = 0 → n = 0 ∧ j = 0 ∧ k = 0) ↔
    (∀ x y z : ℤ, x + y * s + z * s ^ 2 = 0 → x = 0 ∧ y = 0 ∧ z = 0) := by
  subst ha hb
  constructor
  · intro H x y z h
    have := H y (-z) (x + z) (by
      have h2 : (x + y * s + z * s ^ 2) * c = 0 := by rw [h]; ring
      push_cast; linear_combination h2)
    obtain ⟨h1, h2, h3⟩ := this
    refine ⟨?_, h1, ?_⟩ <;> omega
  · intro H n j k h
    have := H (j + k) n (-j) (by
      have h2 : (n * s + j * (1 - s ^ 2) + k) * c = 0 := by push_cast at h; linear_combination h
      rcases mul_eq_zero.1 h2 with h3 | h3
      · push_cast; linear_combination h3
      · exact absurd h3 hc)
    obtain ⟨h1, h2, h3⟩ := this
    refine ⟨h2, ?_, ?_⟩ <;> omega

#print axioms tt2_l14_iff_l16

/-- Equation (21): the cubic for `lam` (`Delta` = determinant of the `d` matrix), from `det = 0` and `lam^2 t = N`. -/
theorem tt2_eq21 (a b c lam t N p d e g m f h l r : ℝ) (ha : a ≠ 0)
    (R1 : p * a + d * b + e * c = lam * (a * t)) (R2 : g * a + m * b + f * c = lam * b)
    (R3 : h * a + l * b + r * c = lam * c) (hN : lam ^ 2 * t = N) :
    p * lam ^ 3 + (-p * (m + r) + e * h + d * g - N) * lam ^ 2
      + ((p * (m * r - f * l) - d * (g * r - f * h) + e * (g * l - m * h)) + N * (m + r)) * lam
      - N * (m * r - l * f) = 0 := by
  have hdet : (p - lam * t) * ((m - lam) * (r - lam) - f * l) - d * (g * (r - lam) - f * h)
      + e * (g * l - (m - lam) * h) = 0 := by
    apply mul_left_cancel₀ ha
    linear_combination ((m - lam) * (r - lam) - f * l) * R1 + (-(d * (r - lam) - e * l)) * R2
      + (d * f - e * (m - lam)) * R3
  linear_combination lam * hdet + ((m - lam) * (r - lam) - f * l) * hN

#print axioms tt2_eq21

/-- Equation (23) (with `v = h f - g (r - lam)`, `w = g l - h (m - lam)` the cofactor vector of Lemma 12 and `b = (t - 1) c`, `lam^2 t = N`). -/
theorem tt2_eq23 (b c lam t N g m f h l r a : ℝ) (hc : c ≠ 0) (hb : b = (t - 1) * c)
    (R2 : g * a + m * b + f * c = lam * b) (R3 : h * a + l * b + r * c = lam * c) (hN : lam ^ 2 * t = N) :
    (g + h) * lam ^ 3 + (g * l - h * m + h * f - g * r) * lam ^ 2 - N * h * lam - N * (g * l - h * m) = 0 := by
  obtain ⟨-, -, hbw⟩ := Erdos634.Draft.BeesonOther1206K.tt2_l12_cross a b c lam g m f h l r R2 R3
  subst hb
  have h1 : (t - 1) * (g * l - h * (m - lam)) = h * f - g * (r - lam) := by
    apply mul_left_cancel₀ hc
    linear_combination hbw
  linear_combination (-(lam ^ 2)) * h1 + (g * l - h * (m - lam)) * hN

#print axioms tt2_eq23

end Erdos634.Draft.BeesonOther1206K4
