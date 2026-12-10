import Mathlib
import Mathlib.NumberTheory.Niven
import Erdos634.Draft.LaczFormalThm33if3

/-!
# Wk40A: arithmetic input for DCG 48 (2012), Theorem 2.1 (iv) existence: `alpha` is not a rational multiple of `pi`

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, Theorem 2.1 (iv), p. 334-335; Discrete Math. 140 (1995), Theorem 3.1); Niven's theorem (Mathlib).

Idea (new here, not in the print): in case (iv) the regularity of the tiling of the regular triangle needs NO knowledge of the construction.  If the tile is not equilateral then
`alpha/pi` is irrational (Niven: `cos alpha` is rational because the sines are commensurable, and `{pi/3, pi/2, 2 pi/3}` are excluded by `gamma in {pi/3, 2 pi/3}`
together with `sin` commensurability), and then the angle sum at a point forces `#alpha = #beta` at every point of every tiling (see `Wk40B`).
* `cos_rat`: `x + y + z = pi`, `sin x, sin y, sin z` pairwise commensurable (two of the three suffice) gives `cos x` rational.
* `not_rat_pi`: with `z in {pi/3, 2 pi/3}` and `(x, y) != (pi/3, pi/3)`: `x` is not a rational multiple of `pi`.
-/

open Erdos634.LaczThm33If Erdos634.Draft.LaczFormal.Thm21

namespace Erdos634.Draft.Wk40

theorem cos_rat (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hsum : x + y + z = Real.pi)
    (hxz : Comm (Real.sin x) (Real.sin z)) (hyz : Comm (Real.sin y) (Real.sin z)) : ∃ q : ℚ, Real.cos x = q := by
  have sz := Real.sin_pos_of_pos_of_lt_pi hz (by linarith)
  obtain ⟨p, hp, hpe⟩ := comm_ratio sz hxz
  obtain ⟨q, hq, hqe⟩ := comm_ratio sz hyz
  have h := sine_rule_cos x y z hsum
  rw [hpe, hqe] at h
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  refine ⟨(q ^ 2 + 1 - p ^ 2) / (2 * q), ?_⟩
  push_cast
  field_simp
  have hs2 : Real.sin z ^ 2 ≠ 0 := by positivity
  apply mul_right_cancel₀ hs2
  linear_combination h

theorem sin_third (z : ℝ) (hz : z = Real.pi / 3 ∨ z = 2 * Real.pi / 3) : Real.sin z = Real.sqrt 3 / 2 := by
  rcases hz with h | h
  · rw [h, Real.sin_pi_div_three]
  · have : z = Real.pi - Real.pi / 3 := by rw [h]; ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]

theorem not_rat_pi (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hsum : x + y + z = Real.pi)
    (hz3 : z = Real.pi / 3 ∨ z = 2 * Real.pi / 3)
    (hxz : Comm (Real.sin x) (Real.sin z)) (hyz : Comm (Real.sin y) (Real.sin z))
    (hne : ¬ (x = Real.pi / 3 ∧ y = Real.pi / 3)) : ¬ ∃ r : ℚ, x = (r : ℝ) * Real.pi := by
  intro hr
  have hcos := cos_rat x y z hx hy hz hsum hxz hyz
  have hpi := Real.pi_pos
  have hmem : x ∈ ({0, Real.pi / 3, Real.pi / 2, Real.pi * (2 / 3), Real.pi} : Set ℝ) :=
    niven_angle_eq hr hcos ⟨hx.le, by linarith⟩
  have hz1 : Real.pi / 3 ≤ z := by rcases hz3 with h | h <;> rw [h] <;> linarith
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h | h | h
  · linarith
  · apply hne
    refine ⟨h, ?_⟩
    rcases hz3 with h3 | h3
    · linarith
    · exfalso; linarith
  · -- x = pi/2: sin x = 1 = p * (sqrt 3 / 2), so sqrt 3 is rational
    obtain ⟨p, hp, hpe⟩ := comm_ratio (Real.sin_pos_of_pos_of_lt_pi hz (by linarith)) hxz
    rw [h, Real.sin_pi_div_two, sin_third z hz3] at hpe
    have hirr : Irrational (Real.sqrt 3) := by
      simpa using Nat.prime_three.irrational_sqrt
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    apply hirr
    refine ⟨2 / p, ?_⟩
    push_cast
    field_simp
    linarith
  · exfalso
    linarith
  · exfalso
    linarith

end Erdos634.Draft.Wk40
