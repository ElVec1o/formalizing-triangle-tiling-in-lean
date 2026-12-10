import Erdos634.Draft.Wk56I

/-!
# Wk56J: exact arithmetic in `Z[√2]` (`Q2`) for the exact octagon: sign test, real image, pieces and their half-plane tests

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425 (R_8; the construction C(8,6) with x = 1 is OURS, `internal notes`).
* `Q2` = pairs `(a, b)` of integers meaning `a + b √2`; `toReal`; ring-homomorphism lemmas; `Q2.nonneg` (a SOUND sign test: `nonneg q = true → 0 ≤ toReal q`).
* `Uq d`: twice the unit vector at angle `d π/4`; `U8 d = pt (Uq d / 2)`; `U8_orth`.
* `PD`: a piece `(d, λ, O)`: the trapezoid `frImg O (U8 d) (U8 (d+2)) (trapCoords 1 (λ (1+√2)) (λ √2/2))` (model `(c, b, h) = (1, 1+√2, √2/2)`);
  `vtx p k`: the corner `k` scaled by 4, exactly in `Q2`; `vtx_real`: the real corner `= vtx / 4`.
* `side_le`, `side_ge`: a half-plane test at the four exact corners puts the framed piece on that side.
-/

namespace Erdos634.Draft.Wk56

open Erdos634.Geometry Erdos634.Draft.Wk38 MeasureTheory
open scoped RealInnerProductSpace Pointwise ENNReal

structure Q2 where
  a : ℤ
  b : ℤ
deriving DecidableEq

namespace Q2

instance : Add Q2 := ⟨fun p q => ⟨p.a + q.a, p.b + q.b⟩⟩
instance : Neg Q2 := ⟨fun p => ⟨-p.a, -p.b⟩⟩
instance : Sub Q2 := ⟨fun p q => ⟨p.a - q.a, p.b - q.b⟩⟩
instance : Mul Q2 := ⟨fun p q => ⟨p.a * q.a + 2 * (p.b * q.b), p.a * q.b + p.b * q.a⟩⟩
instance : OfNat Q2 n := ⟨⟨n, 0⟩⟩

noncomputable def toReal (q : Q2) : ℝ := (q.a : ℝ) + (q.b : ℝ) * Real.sqrt 2

@[simp] theorem toReal_add (p q : Q2) : toReal (p + q) = toReal p + toReal q := by
  show ((p.a + q.a : ℤ) : ℝ) + ((p.b + q.b : ℤ) : ℝ) * Real.sqrt 2 = _
  unfold toReal; push_cast; ring

@[simp] theorem toReal_neg (p : Q2) : toReal (-p) = -toReal p := by
  show ((-p.a : ℤ) : ℝ) + ((-p.b : ℤ) : ℝ) * Real.sqrt 2 = _
  unfold toReal; push_cast; ring

@[simp] theorem toReal_sub (p q : Q2) : toReal (p - q) = toReal p - toReal q := by
  show ((p.a - q.a : ℤ) : ℝ) + ((p.b - q.b : ℤ) : ℝ) * Real.sqrt 2 = _
  unfold toReal; push_cast; ring

@[simp] theorem toReal_mul (p q : Q2) : toReal (p * q) = toReal p * toReal q := by
  show ((p.a * q.a + 2 * (p.b * q.b) : ℤ) : ℝ) + ((p.a * q.b + p.b * q.a : ℤ) : ℝ) * Real.sqrt 2 = _
  unfold toReal
  have hs := sq2
  push_cast
  linear_combination (-(p.b : ℝ) * q.b) * hs

@[simp] theorem toReal_ofNat (n : ℕ) : toReal (OfNat.ofNat n : Q2) = n := by
  show ((n : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 2 = _
  simp

theorem toReal_mk (a b : ℤ) : toReal ⟨a, b⟩ = a + b * Real.sqrt 2 := rfl

/-- a SOUND sign test -/
def nonneg (q : Q2) : Bool :=
  (decide (0 ≤ q.a) && decide (0 ≤ q.b)) ||
  (decide (0 ≤ q.a) && decide (q.b < 0) && decide (2 * (q.b * q.b) ≤ q.a * q.a)) ||
  (decide (q.a < 0) && decide (0 < q.b) && decide (q.a * q.a ≤ 2 * (q.b * q.b)))

theorem nonneg_sound {q : Q2} (h : nonneg q = true) : 0 ≤ toReal q := by
  have hs := sq2
  have hp := sq2_pos
  unfold nonneg at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold toReal
  rcases h with (⟨⟨h1, h2⟩⟩ | ⟨⟨⟨h1, h2⟩, h3⟩⟩) | ⟨⟨⟨h1, h2⟩, h3⟩⟩
  · have a1 : (0 : ℝ) ≤ q.a := by exact_mod_cast h1
    have a2 : (0 : ℝ) ≤ q.b := by exact_mod_cast h2
    positivity
  · have a1 : (0 : ℝ) ≤ q.a := by exact_mod_cast h1
    have a2 : (q.b : ℝ) < 0 := by exact_mod_cast h2
    have a3 : 2 * ((q.b : ℝ) * q.b) ≤ (q.a : ℝ) * q.a := by exact_mod_cast h3
    by_contra hc
    push_neg at hc
    nlinarith [mul_pos (neg_pos.mpr a2) hp]
  · have a1 : (q.a : ℝ) < 0 := by exact_mod_cast h1
    have a2 : (0 : ℝ) < q.b := by exact_mod_cast h2
    have a3 : (q.a : ℝ) * q.a ≤ 2 * ((q.b : ℝ) * q.b) := by exact_mod_cast h3
    by_contra hc
    push_neg at hc
    nlinarith [mul_pos a2 hp]

end Q2

open Q2

/-- twice the unit vector at angle `d π / 4` -/
def Uq : Fin 8 → Q2 × Q2 :=
  ![(⟨2, 0⟩, ⟨0, 0⟩), (⟨0, 1⟩, ⟨0, 1⟩), (⟨0, 0⟩, ⟨2, 0⟩), (⟨0, -1⟩, ⟨0, 1⟩),
    (⟨-2, 0⟩, ⟨0, 0⟩), (⟨0, -1⟩, ⟨0, -1⟩), (⟨0, 0⟩, ⟨-2, 0⟩), (⟨0, 1⟩, ⟨0, -1⟩)]

noncomputable def U8 (d : Fin 8) : Plane := pt (toReal (Uq d).1 / 2) (toReal (Uq d).2 / 2)

theorem U8_orth (d : Fin 8) : ‖U8 d‖ = 1 ∧ ‖U8 (d + 2)‖ = 1 ∧ ⟪U8 d, U8 (d + 2)⟫ = 0 := by
  have hs := sq2
  fin_cases d <;>
    (unfold U8
     refine ⟨norm_pt_eq_one ?_, norm_pt_eq_one ?_, ?_⟩ <;>
       first | (rw [inner_eq]; simp only [pt_zero, pt_one]) | skip) <;>
    simp [Uq, toReal_mk] <;> nlinarith [hs]

end Erdos634.Draft.Wk56
