import Mathlib
import Erdos634.Draft.Wk66A
import Erdos634.Draft.Wk55A

/-!
# Wk66B: the three symmetric trapezoids of an equilateral triangle in a side frame (atom T3-6b, part 2: real-coordinate lemmas and the pieces)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Theorem 2 (`n = 3`: three trapezoids meeting at the centre; the corpus
version in the regular-polygon plane is `Wk56.thm2_n3`, redone here in an arbitrary side frame `(O, u, vv u)` because `TrapDec` needs the exact trapezoid model `c = cot (pi/3)`).
The triangle `0 <= y <= s x`, `y <= s (L - x)` (`s = sqrt 3`, coordinates relative to `xb`) is the union of `Z1 = {0 <= y <= sL/6, y <= s x, s x + y <= 2sL/3}`,
`Z2 = {0 <= y, s x + y <= sL, 2sL/3 <= s x + y, sL/3 <= s x - y}`, `Z3 = {sL/6 <= y, y <= s x, y <= sL - s x, s x - y <= sL/3}`; each is a copy of `trapCoords (s/3) (2L/3) (sL/6)`.
* `mem_fr`: membership in `frImg (O + p u + q vv u) (a u + b vv u) (c u + d vv u) R` in frame coordinates;
* `R1, R2, R3`: the trapezoid inequalities in the three rotated frames simplify to the stated half-planes; `Z1_iff, Z2_iff, Z3_iff`.
-/

namespace Erdos634.Draft.Wk66

open scoped Classical Fin.NatCast RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk38
open Erdos634.Draft.Wk56 (mem_frImg_iff)
open Erdos634.Draft.Wk61 (norm_one_of_sq)

section
variable {u : Plane} (hu : ‖u‖ = 1) (O : Plane)
include hu

theorem norm_cb {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : ‖a • u + b • vv u‖ = 1 := by
  apply norm_one_of_sq (norm_nonneg _); rw [norm_comb hu]; exact h

theorem sub_fpt (p q : ℝ) (z : Plane) :
    z - (O + p • u + q • vv u) = (fx O u z - p) • u + (fy O u z - q) • vv u := by
  have := fpt_fco hu O z
  unfold fpt at this
  conv_lhs => rw [← this]
  module

theorem mem_fr {a b c d p q : ℝ} (h1 : a ^ 2 + b ^ 2 = 1) (h2 : c ^ 2 + d ^ 2 = 1) (h3 : a * c + b * d = 0)
    (R : Set (ℝ × ℝ)) (z : Plane) :
    z ∈ frImg (O + p • u + q • vv u) (a • u + b • vv u) (c • u + d • vv u) R ↔
      (a * (fx O u z - p) + b * (fy O u z - q), c * (fx O u z - p) + d * (fy O u z - q)) ∈ R := by
  rw [mem_frImg_iff (norm_cb hu h1) (norm_cb hu h2) (by rw [inner_comb hu]; exact h3), sub_fpt hu O p q z,
    inner_comb hu, inner_comb hu]
  have e1 : (fx O u z - p) * a + (fy O u z - q) * b = a * (fx O u z - p) + b * (fy O u z - q) := by ring
  have e2 : (fx O u z - p) * c + (fy O u z - q) * d = c * (fx O u z - p) + d * (fy O u z - q) := by ring
  rw [e1, e2]

end

/-- the trapezoid model of the three pieces -/
noncomputable def pieceR (L : ℝ) : Set (ℝ × ℝ) := trapCoords (Real.sqrt 3 / 3) (2 * L / 3) (Real.sqrt 3 * L / 6)

/-- a piece: the model in the frame `(a u + b vv u, c u + d vv u)` at `O + p u + q vv u` -/
noncomputable def ZZ (u O : Plane) (p q a b c d L : ℝ) : Set Plane :=
  frImg (O + p • u + q • vv u) (a • u + b • vv u) (c • u + d • vv u) (pieceR L)

section
variable (x y L : ℝ)

theorem R1 (hL : 0 < L) :
    (0 ≤ y ∧ y ≤ Real.sqrt 3 * L / 6 ∧ y * (Real.sqrt 3 / 3) ≤ x ∧ x ≤ 2 * L / 3 - y * (Real.sqrt 3 / 3)) ↔
    (0 ≤ y ∧ y ≤ Real.sqrt 3 * L / 6 ∧ y ≤ Real.sqrt 3 * x ∧ Real.sqrt 3 * x + y ≤ 2 * Real.sqrt 3 * L / 3) := by
  have hs := sq3_pos'
  have hss := sq3'
  have hx : Real.sqrt 3 * Real.sqrt 3 * x = 3 * x := by rw [hss]
  have hy : Real.sqrt 3 * Real.sqrt 3 * y = 3 * y := by rw [hss]
  have h3 : 0 < Real.sqrt 3 / 3 := by positivity
  constructor
  · rintro ⟨a, b, c, d⟩
    have m1 := mul_le_mul_of_nonneg_left c hs.le
    have m2 := mul_le_mul_of_nonneg_left d hs.le
    refine ⟨a, b, by nlinarith, by nlinarith⟩
  · rintro ⟨a, b, c, d⟩
    have m1 := mul_le_mul_of_nonneg_left c h3.le
    have m2 := mul_le_mul_of_nonneg_left d h3.le
    refine ⟨a, b, by nlinarith, by nlinarith⟩

theorem R2 (hL : 0 < L) :
    (0 ≤ (-(Real.sqrt 3 / 2)) * (x - 2 * L / 3) + (-(1 / 2)) * (y - Real.sqrt 3 * L / 3) ∧
      (-(Real.sqrt 3 / 2)) * (x - 2 * L / 3) + (-(1 / 2)) * (y - Real.sqrt 3 * L / 3) ≤ Real.sqrt 3 * L / 6 ∧
      ((-(Real.sqrt 3 / 2)) * (x - 2 * L / 3) + (-(1 / 2)) * (y - Real.sqrt 3 * L / 3)) * (Real.sqrt 3 / 3) ≤
        1 / 2 * (x - 2 * L / 3) + (-(Real.sqrt 3 / 2)) * (y - Real.sqrt 3 * L / 3) ∧
      1 / 2 * (x - 2 * L / 3) + (-(Real.sqrt 3 / 2)) * (y - Real.sqrt 3 * L / 3) ≤
        2 * L / 3 - ((-(Real.sqrt 3 / 2)) * (x - 2 * L / 3) + (-(1 / 2)) * (y - Real.sqrt 3 * L / 3)) * (Real.sqrt 3 / 3)) ↔
    (0 ≤ y ∧ Real.sqrt 3 * x + y ≤ Real.sqrt 3 * L ∧ 2 * Real.sqrt 3 * L / 3 ≤ Real.sqrt 3 * x + y ∧
      Real.sqrt 3 * L / 3 ≤ Real.sqrt 3 * x - y) := by
  have hs := sq3_pos'
  have hss := sq3'
  have hx : Real.sqrt 3 * Real.sqrt 3 * x = 3 * x := by rw [hss]
  have hy : Real.sqrt 3 * Real.sqrt 3 * y = 3 * y := by rw [hss]
  have hl : Real.sqrt 3 * Real.sqrt 3 * L = 3 * L := by rw [hss]
  have h3 : 0 < Real.sqrt 3 / 3 := by positivity
  have ex : 1 / 2 * (x - 2 * L / 3) + (-(Real.sqrt 3 / 2)) * (y - Real.sqrt 3 * L / 3) = x / 2 - Real.sqrt 3 * y / 2 + L / 6 := by
    linear_combination (L / 6) * hss
  have ey : (-(Real.sqrt 3 / 2)) * (x - 2 * L / 3) + (-(1 / 2)) * (y - Real.sqrt 3 * L / 3) =
      -(Real.sqrt 3 * x) / 2 - y / 2 + Real.sqrt 3 * L / 2 := by ring
  rw [ex, ey]
  constructor
  · rintro ⟨a, b, c, d⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · -- from d: x/2 - sy/2 + L/6 <= 2L/3 - (..)(s/3)
      nlinarith
  · rintro ⟨a, b, c, d⟩
    have m1 := mul_le_mul_of_nonneg_left c h3.le
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith

theorem R3 (hL : 0 < L) :
    (0 ≤ (Real.sqrt 3 / 2) * (x - L / 2) + (-(1 / 2)) * (y - Real.sqrt 3 * L / 2) ∧
      (Real.sqrt 3 / 2) * (x - L / 2) + (-(1 / 2)) * (y - Real.sqrt 3 * L / 2) ≤ Real.sqrt 3 * L / 6 ∧
      ((Real.sqrt 3 / 2) * (x - L / 2) + (-(1 / 2)) * (y - Real.sqrt 3 * L / 2)) * (Real.sqrt 3 / 3) ≤
        (-(1 / 2)) * (x - L / 2) + (-(Real.sqrt 3 / 2)) * (y - Real.sqrt 3 * L / 2) ∧
      (-(1 / 2)) * (x - L / 2) + (-(Real.sqrt 3 / 2)) * (y - Real.sqrt 3 * L / 2) ≤
        2 * L / 3 - ((Real.sqrt 3 / 2) * (x - L / 2) + (-(1 / 2)) * (y - Real.sqrt 3 * L / 2)) * (Real.sqrt 3 / 3)) ↔
    (Real.sqrt 3 * L / 6 ≤ y ∧ y ≤ Real.sqrt 3 * x ∧ y ≤ Real.sqrt 3 * L - Real.sqrt 3 * x ∧
      Real.sqrt 3 * x - y ≤ Real.sqrt 3 * L / 3) := by
  have hs := sq3_pos'
  have hss := sq3'
  have hx : Real.sqrt 3 * Real.sqrt 3 * x = 3 * x := by rw [hss]
  have hy : Real.sqrt 3 * Real.sqrt 3 * y = 3 * y := by rw [hss]
  have hl : Real.sqrt 3 * Real.sqrt 3 * L = 3 * L := by rw [hss]
  have h3 : 0 < Real.sqrt 3 / 3 := by positivity
  have ex : (-(1 / 2)) * (x - L / 2) + (-(Real.sqrt 3 / 2)) * (y - Real.sqrt 3 * L / 2) = -x / 2 - Real.sqrt 3 * y / 2 + L := by
    linear_combination (L / 4) * hss
  have ey : (Real.sqrt 3 / 2) * (x - L / 2) + (-(1 / 2)) * (y - Real.sqrt 3 * L / 2) = (Real.sqrt 3 * x - y) / 2 := by ring
  rw [ex, ey]
  constructor
  · rintro ⟨a, b, c, d⟩
    have m1 := mul_le_mul_of_nonneg_left c hs.le
    have m2 := mul_le_mul_of_nonneg_left d hs.le
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
  · rintro ⟨a, b, c, d⟩
    have m1 := mul_le_mul_of_nonneg_left c h3.le
    have m2 := mul_le_mul_of_nonneg_left d h3.le
    have m3 := mul_le_mul_of_nonneg_left a h3.le
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith

end

end Erdos634.Draft.Wk66
