import Mathlib
import Erdos634.Draft.LaczFormalCombi2

/-!
# Laczkovich, DCG 48 (2012), Lemma 3.8, irregular right-triangle case, part A: the generic arithmetic core and the
cases `s/m = 4/5` and `3/5`

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 3.8, p.341-342), Beeson-Zhang.
`core345`: if `c, s > 0`, `c^2 + s^2 = 1`, `c` irrational and `s` is independent of `Q + Q c + Q c^2` (`SinInd c s`:
`A + B s = 0` with `A, B` in that span forces `A = B = 0`), then every area equation
`(x c + y s + z)(u c + v s + w) = (t/2) c s` (naturals, `t > 0`) has `x = z = v = w = 0` or `y = z = u = w = 0`.
This is the printed argument of equations (9)-(11).  `quad_sinInd`: `SinInd` for `c = (kappa + sqrt 5)/4`,
`s^2 = (5 - kappa sqrt 5)/8`, `kappa = +-1` (`s^2` is not a square of `Q(sqrt 5)`).  `lem38_case45`, `lem38_case35`.
NOTE on the printed text: for `s/m = 3/5` (`alpha = 3 pi/10`) the printed claim "the degree of `sin alpha` exceeds that of
`cos alpha`" is reversed (`sin alpha = (1+sqrt5)/4` has degree 2, `cos alpha` degree 4); it is harmless because the area equation is
symmetric in `sin, cos`, and `lem38_case35` applies the core with the roles exchanged.
-/

open scoped Classical

namespace Erdos634.Laczkovich.L2B6A

open Erdos634.Laczkovich.Combi2

/-- `1, c, c^2` span `A`, `B`; `A + B s = 0` forces both to vanish. -/
def SinInd (c s : ℝ) : Prop :=
  ∀ a0 a1 a2 b0 b1 b2 : ℚ, ((a0 : ℝ) + a1 * c + a2 * c ^ 2) + ((b0 : ℝ) + b1 * c + b2 * c ^ 2) * s = 0 →
    ((a0 : ℝ) + a1 * c + a2 * c ^ 2 = 0 ∧ (b0 : ℝ) + b1 * c + b2 * c ^ 2 = 0)

theorem core345 {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) (hirr : Irrational c)
    (hind : SinInd c s) (x y z u v w t : ℕ) (ht : 0 < t)
    (h : ((x : ℝ) * c + y * s + z) * ((u : ℝ) * c + v * s + w) = (t / 2) * c * s) :
    (x = 0 ∧ v = 0 ∧ z = 0 ∧ w = 0) ∨ (y = 0 ∧ u = 0 ∧ z = 0 ∧ w = 0) := by
  have key := hind ((y * v + z * w : ℕ) : ℚ) ((x * w + u * z : ℕ) : ℚ) ((x * u : ℚ) - (y * v : ℕ))
    ((y * w + z * v : ℕ) : ℚ) ((x * v + y * u : ℚ) - (t : ℚ) / 2) 0 (by
      push_cast
      linear_combination h - ((y : ℝ) * v) * hcs)
  obtain ⟨hA, hB⟩ := key
  push_cast at hA hB
  -- B = 0 : coefficient of c vanishes (c irrational)
  have hB' := irr_lin hirr ((y * w + z * v : ℕ) : ℚ) ((x * v + y * u : ℚ) - (t : ℚ) / 2)
    (by push_cast; linarith)
  have hk' : (x : ℝ) * v + y * u = t / 2 := by
    have := congrArg ((↑) : ℚ → ℝ) hB'.2
    push_cast at this; linarith
  have hyw : (y * w + z * v : ℕ) = 0 := by
    have : ((y * w + z * v : ℕ) : ℚ) = 0 := hB'.1
    exact_mod_cast this
  -- A = 0 : sum of non-negative terms
  have hA' : (x : ℝ) * u * c ^ 2 + ((x : ℝ) * w + u * z) * c + (y : ℝ) * v * s ^ 2 + (z : ℝ) * w = 0 := by
    linear_combination hA + ((y : ℝ) * v) * hcs
  have c2 : 0 < c ^ 2 := by positivity
  have s2 : 0 < s ^ 2 := by positivity
  have n1 : 0 ≤ (x : ℝ) * u * c ^ 2 := by positivity
  have n2 : 0 ≤ ((x : ℝ) * w + u * z) * c := by positivity
  have n3 : 0 ≤ (y : ℝ) * v * s ^ 2 := by positivity
  have n4 : 0 ≤ (z : ℝ) * w := by positivity
  have e1 : (x : ℝ) * u * c ^ 2 = 0 := by linarith
  have e2 : ((x : ℝ) * w + u * z) * c = 0 := by linarith
  have e3 : (y : ℝ) * v * s ^ 2 = 0 := by linarith
  have e4 : (z : ℝ) * w = 0 := by linarith
  have hxu : x * u = 0 := by
    have : (x : ℝ) * u = 0 := by
      rcases mul_eq_zero.mp e1 with h | h
      · exact h
      · exact absurd h c2.ne'
    exact_mod_cast this
  have hxwuz : x * w + u * z = 0 := by
    have : (x : ℝ) * w + u * z = 0 := by
      rcases mul_eq_zero.mp e2 with h | h
      · exact h
      · exact absurd h hc.ne'
    exact_mod_cast this
  have hyv : y * v = 0 := by
    have : (y : ℝ) * v = 0 := by
      rcases mul_eq_zero.mp e3 with h | h
      · exact h
      · exact absurd h s2.ne'
    exact_mod_cast this
  have hzw : z * w = 0 := by exact_mod_cast e4
  obtain ⟨hxw, huz⟩ := Nat.add_eq_zero_iff.mp hxwuz
  obtain ⟨hyw0, hzv⟩ := Nat.add_eq_zero_iff.mp hyw
  have hpos : 0 < x * v + y * u := by
    have : (0 : ℝ) < ((x * v + y * u : ℕ) : ℝ) := by push_cast; rw [hk']; positivity
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos (x * v) with h0 | h0
  · have hyu : 0 < y * u := by rw [h0] at hpos; omega
    have hy : 0 < y := Nat.pos_of_mul_pos_right hyu
    have hu : 0 < u := Nat.pos_of_mul_pos_left hyu
    left
    exact ⟨(Nat.mul_eq_zero.mp hxu).resolve_right hu.ne', (Nat.mul_eq_zero.mp hyv).resolve_left hy.ne',
      (Nat.mul_eq_zero.mp huz).resolve_left hu.ne', (Nat.mul_eq_zero.mp hyw0).resolve_left hy.ne'⟩
  · have hx : 0 < x := Nat.pos_of_mul_pos_right h0
    have hv : 0 < v := Nat.pos_of_mul_pos_left h0
    right
    exact ⟨(Nat.mul_eq_zero.mp hyv).resolve_right hv.ne', (Nat.mul_eq_zero.mp hxu).resolve_left hx.ne',
      (Nat.mul_eq_zero.mp hzv).resolve_right hv.ne', (Nat.mul_eq_zero.mp hxw).resolve_left hx.ne'⟩

end Erdos634.Laczkovich.L2B6A
