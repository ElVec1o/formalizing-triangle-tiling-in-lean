import Erdos634.Draft.Wk104H
import Erdos634.Draft.Wk104I
import Erdos634.Draft.Wk57E

/-!
# Wk104J: DCG 19 Theorem 2 (geometric half) for all `3 <= n <= 18`; negative controls, 2026-12-01

NOTE, UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Theorem 2.
`n = 3, 4, 6`: `Wk56` (the print's construction); `n = 5`: `Wk57` (our five-piece construction); `n = 7..18`: `Wk104G`.
NOT claimed: `n >= 19`; Proposition 1 (`s(R_n) = ∞`).
-/

namespace Erdos634.Draft.Wk104

open Erdos634.Draft.Wk56

theorem thm2_upto18 (n : ℕ) (h1 : 3 ≤ n) (h2 : n ≤ 18) : Thm2Stmt n := by
  interval_cases n
  · exact Erdos634.Draft.Wk56.thm2_n3
  · exact Erdos634.Draft.Wk56.thm2_n4
  · exact Erdos634.Draft.Wk57E.thm2_n5
  · exact Erdos634.Draft.Wk56.thm2_n6
  · exact thm2_7
  · exact thm2_8
  · exact thm2_9
  · exact thm2_10
  · exact thm2_11
  · exact thm2_12
  · exact thm2_13
  · exact thm2_14
  · exact thm2_15
  · exact thm2_16
  · exact thm2_17
  · exact thm2_18

/-! ## negative controls -/

/-- the sign test is not trivially true: one step short, `R_18` does not close -/
theorem ctl_gcheck_short : gcheck 939692620785908384054109277324 36 = false := by decide +kernel

/-- nor does it pass with the enclosure of `cos (2π/19)`-size values: `c = 0.945817...` (K = 60) -/
theorem ctl_gcheck_19 : gcheck 945817241700634679019665714284 60 = false := by decide +kernel

/-- a wrong enclosure fails the Chebyshev sign test: shifted by `5` units, both ends lie above `cos (2π/7)` -/
theorem ctl_uInt_wrong : ¬ 0 < (uInt 623489801858733530525004884009 6).1 := by decide +kernel

/-- `no_chain` is not vacuous in its numeric hypothesis: `cos (2π/19)` satisfies it -/
theorem wit_leg_pos_19 : ∀ (y : ℕ → ℝ) (m : ℕ), (∀ j < m, 0 ≤ y j) → 0 < (sty (co 19) y m).1 := fun y m hy =>
  leg_pos (co 19) (cube_bound 19 le_rfl).1 (cube_bound 19 le_rfl).2 y m hy

/-- and fails at `n = 18` (consistently with the closing chain for `R_18`) -/
theorem ctl_cube_18 : ¬ (27 / 32 ≤ co 18 ^ 3) := by
  intro h
  have : NeZero 18 := ⟨by norm_num⟩
  have h1 := co_lt_one 18 (by norm_num)
  have hg := greedy_pos (co 18) h1 h 38
  have hc := cos_encl 18 (by norm_num) 939692620785908384054109277324 17 (by norm_num) (by decide +kernel) (by decide +kernel)
    (1 - (9.4245 / 18) ^ 2 / 2 + (9.4245 / 18) ^ 4 * (5 / 96)) (1 - (3.1416 / 18) ^ 2 / 2)
    (by
      have := Real.pi_gt_d4
      refine cos_up_small (by norm_num) (by norm_num) ?_ ?_
      · rw [le_div_iff₀ (by norm_num)]; push_cast; rw [div_mul_cancel₀ _ (by norm_num)]; linarith
      · push_cast; rw [div_le_iff₀ (by norm_num)]; linarith [Real.pi_pos])
    (by
      have := Real.pi_lt_d4
      refine cos_low (by positivity) ?_
      push_cast
      linarith [div_le_div_of_nonneg_right this.le (show (0:ℝ) ≤ 18 by norm_num)])
    (by norm_num [Sc]) (by norm_num [Sc])
  have e : co 18 = Real.cos (2 * Real.pi / (18:ℕ)) := rfl
  rw [← e] at hc
  have g := (greedy_of_check 939692620785908384054109277324 (by norm_num) (co 18) hc.1 hc.2 37 (by decide +kernel)).2
  rw [gq_eq] at g
  exact lt_asymm hg g

/-- an exact count is a real restriction: `R_7` is not the union of zero pieces -/
theorem ctl_dec_zero : ¬ DecExactly (Erdos634.Draft.Wk56.regPoly 7 1) 0 := by
  rintro ⟨c, b, h, F, -, -, -, hN, -, hU, -⟩
  rw [Finset.card_eq_zero] at hN
  rw [hN] at hU
  have : (0 : Erdos634.Geometry.Plane) ∈ Erdos634.Draft.Wk56.regPoly 7 1 := by
    intro k; simp
  rw [← hU] at this
  simp at this

end Erdos634.Draft.Wk104
