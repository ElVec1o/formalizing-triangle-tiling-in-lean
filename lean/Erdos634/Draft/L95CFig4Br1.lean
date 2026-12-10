import Erdos634.Draft.L95CFig4Gen
import Erdos634.Draft.L95CSmul
import Erdos634.Draft.L95CBridge

/-!
# L95C Fig4Br: the printed Theorem 2.4 (first triple) FROM THE PICTURE (Stage C2 bridge, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Thm 2.4, Fig. 4), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
GENERATED parts by internal working notes.  Part 1: squared sides of the Fig. 4 points as perfect squares:
`dsq(F4_X, F4_Y) = 16 s^4 c^2 (N/D)^2`, `c = cos(alpha/2)`; the ratio `N/D` (a rational function of `s`) is the side divided by `c` in the picture scaled by `4 s^2`.
-/

namespace Erdos634.L95C.F4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.L95C.Gen

theorem dsq_AB (s c : ℝ) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) :
    dsq (F4_A s c) (F4_B s c) = 16 * s ^ 4 * c ^ 2 * ((1) / (1)) ^ 2 := by
  have hD : (1 : ℝ) ≠ 0 := by positivity
  rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 hD)]
  simp only [dsq, F4_A, F4_B]
  linear_combination (64*s^8 - 64*s^6) * hcs

theorem dsq_BC (s c : ℝ) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) :
    dsq (F4_B s c) (F4_C s c) = 16 * s ^ 4 * c ^ 2 * ((2*s) / (1)) ^ 2 := by
  have hD : (1 : ℝ) ≠ 0 := by positivity
  rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 hD)]
  simp only [dsq, F4_B, F4_C]
  linear_combination (64*s^8 - 64*s^6) * hcs

theorem dsq_CA (s c : ℝ) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) :
    dsq (F4_C s c) (F4_A s c) = 16 * s ^ 4 * c ^ 2 * ((1 - 4*s^2) / (1)) ^ 2 := by
  have hD : (1 : ℝ) ≠ 0 := by positivity
  rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 hD)]
  simp only [dsq, F4_C, F4_A]
  linear_combination (0) * hcs

theorem dsq_CD (s c : ℝ) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) :
    dsq (F4_C s c) (F4_D s c) = 16 * s ^ 4 * c ^ 2 * ((16*s^4 - 8*s^2 + 1) / (2*s)) ^ 2 := by
  have hD : (2*s : ℝ) ≠ 0 := by positivity
  rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 hD)]
  simp only [dsq, F4_C, F4_D]
  linear_combination (4096*s^14 - 8192*s^12 + 5632*s^10 - 1792*s^8 + 272*s^6 - 16*s^4) * hcs

theorem dsq_DA (s c : ℝ) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) :
    dsq (F4_D s c) (F4_A s c) = 16 * s ^ 4 * c ^ 2 * ((1 - 4*s^2) / (2*s)) ^ 2 := by
  have hD : (2*s : ℝ) ≠ 0 := by positivity
  rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 hD)]
  simp only [dsq, F4_D, F4_A]
  linear_combination (4096*s^14 - 8192*s^12 + 5632*s^10 - 1792*s^8 + 272*s^6 - 16*s^4) * hcs

theorem dsq_DE (s c : ℝ) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) :
    dsq (F4_D s c) (F4_E s c) = 16 * s ^ 4 * c ^ 2 * ((1 - 4*s^2) / (4*s^2)) ^ 2 := by
  have hD : (4*s^2 : ℝ) ≠ 0 := by positivity
  rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 hD)]
  simp only [dsq, F4_D, F4_E]
  linear_combination (0) * hcs

theorem dsq_EA (s c : ℝ) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) :
    dsq (F4_E s c) (F4_A s c) = 16 * s ^ 4 * c ^ 2 * ((16*s^4 - 8*s^2 + 1) / (4*s^2)) ^ 2 := by
  have hD : (4*s^2 : ℝ) ≠ 0 := by positivity
  rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 hD)]
  simp only [dsq, F4_E, F4_A]
  linear_combination (16384*s^16 - 32768*s^14 + 22528*s^12 - 7168*s^10 + 1088*s^8 - 64*s^6) * hcs

theorem dsq_CF (s c : ℝ) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) :
    dsq (F4_C s c) (F4_F s c) = 16 * s ^ 4 * c ^ 2 * ((16*s^4 - 8*s^2 + 1) / (4*s^2)) ^ 2 := by
  have hD : (4*s^2 : ℝ) ≠ 0 := by positivity
  rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 hD)]
  simp only [dsq, F4_C, F4_F]
  linear_combination (16384*s^16 - 32768*s^14 + 22528*s^12 - 7168*s^10 + 1088*s^8 - 64*s^6) * hcs

theorem dsq_FD (s c : ℝ) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) :
    dsq (F4_F s c) (F4_D s c) = 16 * s ^ 4 * c ^ 2 * ((-64*s^6 + 48*s^4 - 12*s^2 + 1) / (4*s^2)) ^ 2 := by
  have hD : (4*s^2 : ℝ) ≠ 0 := by positivity
  rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 hD)]
  simp only [dsq, F4_F, F4_D]
  linear_combination (0) * hcs

theorem dsq_GB (s c : ℝ) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) :
    dsq (F4_G s c) (F4_B s c) = 16 * s ^ 4 * c ^ 2 * ((16*s^4 - 4*s^2 + 1) / (4*s^2)) ^ 2 := by
  have hD : (4*s^2 : ℝ) ≠ 0 := by positivity
  rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 hD)]
  simp only [dsq, F4_G, F4_B]
  linear_combination (16384*s^16 - 24576*s^14 + 11264*s^12 - 3584*s^10 + 576*s^8 - 64*s^6) * hcs

theorem dsq_GF (s c : ℝ) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) :
    dsq (F4_G s c) (F4_F s c) = 16 * s ^ 4 * c ^ 2 * ((1) / (1)) ^ 2 := by
  have hD : (1 : ℝ) ≠ 0 := by positivity
  rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 hD)]
  simp only [dsq, F4_G, F4_F]
  linear_combination (0) * hcs

theorem dsq_BF (s c : ℝ) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) :
    dsq (F4_B s c) (F4_F s c) = 16 * s ^ 4 * c ^ 2 * (512*s^8 - 320*s^6 + 112*s^4 - 16*s^2 + 1) / (16*s^4) := by
  have hD : (16*s^4 : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hD]
  simp only [dsq, F4_B, F4_F]
  linear_combination (16384*s^16 - 24576*s^14 + 11264*s^12 - 3584*s^10 + 576*s^8 - 64*s^6) * hcs

theorem dsq_FC (s c : ℝ) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) :
    dsq (F4_F s c) (F4_C s c) = 16 * s ^ 4 * c ^ 2 * ((16*s^4 - 8*s^2 + 1) / (4*s^2)) ^ 2 := by
  have hD : (4*s^2 : ℝ) ≠ 0 := by positivity
  rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 hD)]
  simp only [dsq, F4_F, F4_C]
  linear_combination (16384*s^16 - 32768*s^14 + 22528*s^12 - 7168*s^10 + 1088*s^8 - 64*s^6) * hcs

theorem dsq_BE (s c : ℝ) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) :
    dsq (F4_B s c) (F4_E s c) = 16 * s ^ 4 * c ^ 2 * ((16*s^4 - 4*s^2 + 1) / (4*s^2)) ^ 2 := by
  have hD : (4*s^2 : ℝ) ≠ 0 := by positivity
  rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 hD)]
  simp only [dsq, F4_B, F4_E]
  linear_combination (16384*s^16 - 24576*s^14 + 11264*s^12 - 3584*s^10 + 576*s^8 - 64*s^6) * hcs

theorem dsq_GE (s c : ℝ) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) :
    dsq (F4_G s c) (F4_E s c) = 16 * s ^ 4 * c ^ 2 * ((-32*s^6 + 24*s^4 - 6*s^2 + 1) / (2*s^2)) ^ 2 := by
  have hD : (2*s^2 : ℝ) ≠ 0 := by positivity
  rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 hD)]
  simp only [dsq, F4_G, F4_E]
  linear_combination (0) * hcs

end Erdos634.L95C.F4
