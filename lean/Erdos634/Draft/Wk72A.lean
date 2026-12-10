import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Wk72A: a verified exact-arithmetic interface `Alg` (computable ring with a real image, an exact zero test and a rational enclosure)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425 (Theorem 2); the use of exact arithmetic in number fields with certified sign tests follows the
octagon of `Wk56J` (`Z[√2]`); here the layer is generic (towers of polynomial extensions, `Wk72B`, `Wk72C`).

* `IV = ℚ × ℚ`, `InIV a x` (`a.1 ≤ x ≤ a.2`), `ivAdd`, `ivNeg`, `ivMul` (midpoint-radius form), each with a soundness theorem.
* `Alg`: a type `S` of computable elements with operations, a real image `ev` (ring homomorphism laws proved), a Boolean exact zero test `isZero` (sound: `isZero a = true → ev a = 0`)
  and a rational enclosure `iv` (sound: `ev a ∈ iv a`).
* `Alg.nonneg A e` (`isZero` or lower bound `≥ 0`), `Alg.pos`: SOUND sign tests, no irrationality assumed.
* `zAlg`: the integers.
-/

namespace Erdos634.Draft.Wk72

abbrev IV := ℚ × ℚ

def InIV (a : IV) (x : ℝ) : Prop := (a.1 : ℝ) ≤ x ∧ x ≤ (a.2 : ℝ)

def ivAdd (a b : IV) : IV := (a.1 + b.1, a.2 + b.2)

def ivNeg (a : IV) : IV := (-a.2, -a.1)

/-- midpoint-radius product: `(m₁ m₂ ± (|m₁| r₂ + |m₂| r₁ + r₁ r₂))` -/
def ivMul (a b : IV) : IV :=
  let m1 := (a.1 + a.2) / 2
  let r1 := (a.2 - a.1) / 2
  let m2 := (b.1 + b.2) / 2
  let r2 := (b.2 - b.1) / 2
  let e := |m1| * r2 + |m2| * r1 + r1 * r2
  (m1 * m2 - e, m1 * m2 + e)

theorem ivAdd_sound {a b : IV} {x y : ℝ} (hx : InIV a x) (hy : InIV b y) : InIV (ivAdd a b) (x + y) := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  unfold InIV ivAdd
  push_cast
  constructor <;> linarith

theorem ivNeg_sound {a : IV} {x : ℝ} (hx : InIV a x) : InIV (ivNeg a) (-x) := by
  obtain ⟨hx1, hx2⟩ := hx
  unfold InIV ivNeg
  push_cast
  constructor <;> linarith

theorem ivMul_sound {a b : IV} {x y : ℝ} (hx : InIV a x) (hy : InIV b y) : InIV (ivMul a b) (x * y) := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  unfold InIV ivMul
  simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_abs, Rat.cast_ofNat]
  set m1 : ℝ := ((a.1 : ℝ) + a.2) / 2 with hm1
  set r1 : ℝ := ((a.2 : ℝ) - a.1) / 2 with hr1
  set m2 : ℝ := ((b.1 : ℝ) + b.2) / 2 with hm2
  set r2 : ℝ := ((b.2 : ℝ) - b.1) / 2 with hr2
  have ex : |x - m1| ≤ r1 := abs_le.mpr ⟨by rw [hm1, hr1]; linarith, by rw [hm1, hr1]; linarith⟩
  have ey : |y - m2| ≤ r2 := abs_le.mpr ⟨by rw [hm2, hr2]; linarith, by rw [hm2, hr2]; linarith⟩
  have h1 : |m1 * (y - m2)| ≤ |m1| * r2 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ey (abs_nonneg _)
  have h2 : |m2 * (x - m1)| ≤ |m2| * r1 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ex (abs_nonneg _)
  have h3 : |(x - m1) * (y - m2)| ≤ r1 * r2 := by
    rw [abs_mul]; exact mul_le_mul ex ey (abs_nonneg _) ((abs_nonneg _).trans ex)
  have key : x * y - m1 * m2 = m1 * (y - m2) + m2 * (x - m1) + (x - m1) * (y - m2) := by ring
  have hb : |x * y - m1 * m2| ≤ |m1| * r2 + |m2| * r1 + r1 * r2 := by
    rw [key]
    calc |m1 * (y - m2) + m2 * (x - m1) + (x - m1) * (y - m2)|
        ≤ |m1 * (y - m2) + m2 * (x - m1)| + |(x - m1) * (y - m2)| := abs_add_le _ _
      _ ≤ |m1 * (y - m2)| + |m2 * (x - m1)| + |(x - m1) * (y - m2)| := by
          have := abs_add_le (m1 * (y - m2)) (m2 * (x - m1)); linarith
      _ ≤ _ := by linarith
  have := abs_le.mp hb
  constructor <;> linarith [this.1, this.2]

/-- a computable commutative ring with a real image, an exact zero test and a rational enclosure -/
structure Alg where
  S : Type
  add : S → S → S
  neg : S → S
  mul : S → S → S
  zero : S
  one : S
  ofInt : ℤ → S
  ev : S → ℝ
  isZero : S → Bool
  iv : S → IV
  ev_add : ∀ a b, ev (add a b) = ev a + ev b
  ev_neg : ∀ a, ev (neg a) = - ev a
  ev_mul : ∀ a b, ev (mul a b) = ev a * ev b
  ev_zero : ev zero = 0
  ev_one : ev one = 1
  ev_ofInt : ∀ k : ℤ, ev (ofInt k) = (k : ℝ)
  isZero_sound : ∀ a, isZero a = true → ev a = 0
  iv_sound : ∀ a, InIV (iv a) (ev a)

namespace Alg

variable (A : Alg)

def sub (a b : A.S) : A.S := A.add a (A.neg b)

theorem ev_sub (a b : A.S) : A.ev (A.sub a b) = A.ev a - A.ev b := by
  unfold sub; rw [A.ev_add, A.ev_neg]; ring

/-- sound sign test: exactly zero, or the lower enclosure bound is `≥ 0` -/
def nonneg (e : A.S) : Bool := A.isZero e || decide (0 ≤ (A.iv e).1)

theorem nonneg_sound {e : A.S} (h : A.nonneg e = true) : 0 ≤ A.ev e := by
  unfold nonneg at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [A.isZero_sound e h]
  · have h1 : (0 : ℚ) ≤ (A.iv e).1 := of_decide_eq_true h
    have h2 : ((0 : ℚ) : ℝ) ≤ ((A.iv e).1 : ℝ) := Rat.cast_le.mpr h1
    have := (A.iv_sound e).1
    simp only [Rat.cast_zero] at h2
    linarith

/-- sound strict positivity test -/
def pos (e : A.S) : Bool := decide (0 < (A.iv e).1)

theorem pos_sound {e : A.S} (h : A.pos e = true) : 0 < A.ev e := by
  have h1 : (0 : ℚ) < (A.iv e).1 := of_decide_eq_true h
  have h2 : ((0 : ℚ) : ℝ) < ((A.iv e).1 : ℝ) := Rat.cast_lt.mpr h1
  have := (A.iv_sound e).1
  simp only [Rat.cast_zero] at h2
  linarith

end Alg

/-- the integers -/
def zAlg : Alg where
  S := ℤ
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  zero := 0
  one := 1
  ofInt := id
  ev := fun z => (z : ℝ)
  isZero := fun z => decide (z = 0)
  iv := fun z => ((z : ℚ), (z : ℚ))
  ev_add := by intro a b; push_cast; ring
  ev_neg := by intro a; push_cast; ring
  ev_mul := by intro a b; push_cast; ring
  ev_zero := by simp
  ev_one := by simp
  ev_ofInt := by intro k; rfl
  isZero_sound := by
    intro a h
    have : a = 0 := of_decide_eq_true h
    simp [this]
  iv_sound := by
    intro a
    unfold InIV
    simp

end Erdos634.Draft.Wk72
