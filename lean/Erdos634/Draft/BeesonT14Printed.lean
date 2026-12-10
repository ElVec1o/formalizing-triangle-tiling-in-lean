import Erdos634.Draft.BeesonT14General
import Erdos634.Draft.BeesonT14Count

/-!
# BeesonT14Printed (release module, internal notes LEANPASS 2026-12-10)

Beeson, "Triangle tiling" (arXiv 1206.2229 v4), Theorem 14 in its PRINTED form (p. 65: `c | a^2`, `a < c`,
`b = c - a^2/c`, `c < 2b`, `j = lcm(a,c)/c`, `N = j^2 (b+c)(b+2c)`), derived from the parametric
`BeesonT14General.beeson_thm14`.  The proof is copied verbatim from the scratch file
`FBG_Thm14Printed_Scratch20261115.lean` (internal notes AI reader, 2026-11-15; the scratch file is left unchanged and is not part of
the release); only the namespace differs.  Credit: Michael Beeson (arXiv 1206.2229), Beeson-Zhang, Laczkovich.
Internal statement read only; no outside check.  Formalization debt, not progress on the /goal.
-/

namespace Erdos634.Draft.BeesonT14Printed

open Erdos634.Geometry Erdos634.CertCoord Erdos634.CertGeom Erdos634.RegionDissection
  Erdos634.ZhangPara Erdos634.ZhangSporadic

theorem beeson_thm14_printed (a b c : ℕ) (ha : 0 < a) (hac : a < c)
    (hdiv : c ∣ a * a) (hb : b = c - a * a / c) (hb2 : c < 2 * b) :
    ∃ (T : Tri) (x0 y0 x1 y1 x2 y2 : ℝ) (_ : 0 < det3 x0 y0 x1 y1 x2 y2),
      dist (T.pts 0) (T.pts 1) ^ 2 = (c : ℝ) ^ 2 ∧ dist (T.pts 0) (T.pts 2) ^ 2 = (b : ℝ) ^ 2 ∧
      dist (T.pts 1) (T.pts 2) ^ 2 = (a : ℝ) ^ 2 ∧
      (x1 - x0) ^ 2 + (y1 - y0) ^ 2 = (((Nat.lcm a c / c) * c ^ 2 : ℕ) : ℝ) ^ 2 ∧
      (x2 - x0) ^ 2 + (y2 - y0) ^ 2 = (((Nat.lcm a c / c) * b * (b + 2 * c) : ℕ) : ℝ) ^ 2 ∧
      (x2 - x1) ^ 2 + (y2 - y1) ^ 2 = (((Nat.lcm a c / c) * c * (b + c) : ℕ) : ℝ) ^ 2 ∧
      Dis T (TriSet x0 y0 x1 y1 x2 y2) ((Nat.lcm a c / c) ^ 2 * (b + c) * (b + 2 * c)) := by
  have hc : 0 < c := by omega
  obtain ⟨q, hq⟩ := hdiv
  have hqd : a * a / c = q := by rw [hq]; exact Nat.mul_div_cancel_left q hc
  rw [hqd] at hb
  have hqc : q < c := by
    by_contra hcon
    push_neg at hcon
    nlinarith [Nat.mul_le_mul_left c hcon, Nat.mul_lt_mul'' hac hac]
  have hb0 : 0 < b := by omega
  have h : a * a + c * b = c * c := by
    have : c * b = c * c - c * q := by rw [hb, Nat.mul_sub]
    have hle : c * q ≤ c * c := Nat.mul_le_mul_left c hqc.le
    omega
  obtain ⟨m, hm⟩ := Nat.dvd_lcm_left a c
  obtain ⟨j, hj⟩ := Nat.dvd_lcm_right a c
  have hjd : Nat.lcm a c / c = j := by rw [hj]; exact Nat.mul_div_cancel_left j hc
  rw [hjd]
  have hlpos : 0 < Nat.lcm a c := Nat.lcm_pos ha hc
  have hj0 : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0] at hj; omega
    · exact h0
  have hmj : a * m = c * j := hm.symm.trans hj
  -- b > q
  have hbq : q < b := by omega
  -- m*b > j*a  (multiply by a)
  have hgt : j * a < m * b := by
    have h1 : a * (j * a) < a * (m * b) := by
      have e1 : a * (j * a) = j * (c * q) := by rw [← hq]; ring
      have e2 : a * (m * b) = (c * j) * b := by rw [← hmj]; ring
      rw [e1, e2]
      have : j * (c * q) < j * (c * b) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hbq hc) hj0
      nlinarith
    exact Nat.lt_of_mul_lt_mul_left h1
  obtain ⟨r, hr⟩ : ∃ r, m * b = j * a + r := ⟨m * b - j * a, by omega⟩
  have hr0 : 0 < r := by omega
  have hrr : (j * a + r) * a = j * c * b := by
    rw [← hr]
    have : (m * b) * a = (a * m) * b := by ring
    rw [this, hmj]; ring
  have hcount := BeesonT14Count.thm14_count a b c j r h hrr
  rw [← hcount]
  exact BeesonT14General.beeson_thm14 a b c j r ha hb0 hj0 hr0 h hrr

end Erdos634.Draft.BeesonT14Printed

#print axioms Erdos634.Draft.BeesonT14Printed.beeson_thm14_printed
