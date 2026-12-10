import Erdos634.Draft.Wk104K

/-!
# Wk104L: the print's construction with ONE shape for every `7 <= n <= 18`, with exact piece counts, 2026-12-01

NOTE, UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Theorem 2 (chain of similar symmetric trapezoids).
With all links of one shape `x` (`y_i = x a_i`), `chain_linear` reads `a_m = g_m + Σ_{j<m} x a_j g_{m-1-j}`; so `a_m(x) >= g_m > 0` for every `m <= K` and
every `x >= 0` (positivity of the legs along the WHOLE parameter half-line), and the intermediate value theorem gives `x > 0` with `a_{K+1}(x) = 0`.
Hence `R_n` is the union of EXACTLY `n (K+1)` similar symmetric trapezoids.  This route does not use `Wk104D`/`Wk104E`.
-/

namespace Erdos634.Draft.Wk104

open scoped Classical
open Filter Topology
open Erdos634.Geometry Erdos634.Draft.Wk38 Erdos634.Draft.Wk56

theorem legs_ge_greedy (c x : ℝ) (hx : 0 ≤ x) (K : ℕ) (hpos : ∀ i ≤ K, 0 < gq c i) :
    ∀ m ≤ K, 0 < (st c (fun _ => x) m).1 := by
  have bridge : ∀ m, sty c (fun i => x * (st c (fun _ => x) i).1) m = st c (fun _ => x) m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => simp only [sty, st, ih]
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have h := (chain_linear c (fun i => x * (st c (fun _ => x) i).1) m).1
    rw [bridge] at h
    rw [h]
    have h1 : 0 < (G c m).1 := by rw [← gq_eq]; exact hpos m hm
    have h2 : 0 ≤ ∑ j ∈ Finset.range m, x * (st c (fun _ => x) j).1 * (G c (m - 1 - j)).1 := by
      refine Finset.sum_nonneg (fun j hj => ?_)
      have hj' : j < m := Finset.mem_range.mp hj
      have a := ih j hj' (by omega)
      have g : 0 < (G c (m - 1 - j)).1 := by rw [← gq_eq]; exact hpos _ (by omega)
      exact mul_nonneg (mul_nonneg hx a.le) g.le
    linarith

/-- **the print's construction from the greedy sequence**: `n (K+1)` similar symmetric trapezoids -/
theorem thm2_exact_of_greedy (n : ℕ) (hn : 5 ≤ n) (K : ℕ) (hpos : ∀ i ≤ K, 0 < gq (co n) i) (hneg : gq (co n) (K + 1) < 0) :
    ∀ ρ : ℝ, 0 < ρ → DecExactly (regPoly n ρ) ((K + 1) * n) := by
  have : NeZero n := ⟨by omega⟩
  set c := co n with hc
  have cont3 : ∀ m, Continuous (fun x : ℝ => st c (fun _ => x) m) := by
    intro m
    induction m with
    | zero => simp only [st]; exact continuous_const
    | succ m ih =>
      simp only [st]
      fun_prop
  have f0 : (st c (fun _ => (0:ℝ)) (K+1)).1 < 0 := hneg
  have big : ∀ᶠ T : ℝ in atTop, 0 < (st c (fun _ => T) (K+1)).1 ∧ 0 < T := by
    refine Filter.Eventually.and ?_ (eventually_gt_atTop 0)
    filter_upwards [(st_large c (K+1)).1.eventually (lt_mem_nhds one_pos), eventually_gt_atTop 0] with T h1 h2
    have := mul_pos h1 (pow_pos h2 (K+1))
    rwa [div_mul_cancel₀ _ (pow_pos h2 (K+1)).ne'] at this
  obtain ⟨X, hX, hX0⟩ := big.exists
  obtain ⟨x, hx, hroot⟩ := intermediate_value_Icc hX0.le ((cont3 (K+1)).fst).continuousOn ⟨f0.le, hX.le⟩
  simp only at hroot
  have xpos : 0 < x := by
    refine lt_of_le_of_ne hx.1 (fun h => ?_)
    rw [← h] at hroot
    linarith
  set a := fun i => (st c (fun _ => x) i).1 with ha
  set b := fun i => (st c (fun _ => x) i).2.1 with hb
  set e := fun i => (st c (fun _ => x) i).2.2 with he
  have apos : ∀ i ≤ K, 0 < a i := legs_ge_greedy c x xpos.le K hpos
  have H : Chain n a b e (fun i => x * a i) K :=
    { a0 := rfl
      b0 := rfl
      e0 := rfl
      ra := fun i _ => by simp only [ha, he, st, ← hc]
      rb := fun i _ => by simp only [ha, hb, st]
      re := fun i _ => by simp only [ha, hb, he, st]
      apos := apos
      ypos := fun i hi => mul_pos xpos (apos i hi)
      close := hroot }
  have dec := exact_of_chain n hn H xpos (fun i _ => rfl)
  intro ρ hρ
  have hrad := rad_pos n hn H
  have h := DecExactly_smul dec (div_pos hρ hrad)
  rwa [regPoly_scale n (div_pos hρ hrad), div_mul_cancel₀ _ hrad.ne'] at h

/-- the per-`n` assembly for the exact counts -/
theorem exact_of_checks (n : ℕ) (hn : 7 ≤ n) (L : ℤ) (m K N : ℕ) (hm : m + 1 = n) (hL : 0 ≤ L)
    (hsl : 0 < (uInt L m).1) (hsh : (uInt (L + 1) m).1 < 0) (hg : gcheck L K = true) (hN : (K + 1) * n = N)
    (w1 w2 : ℝ) (h3 : Real.cos (3 * Real.pi / n) ≤ w1) (h1 : w2 ≤ Real.cos (Real.pi / n))
    (hw1 : w1 < (L:ℝ) / (Sc:ℝ)) (hw2 : ((L + 1 : ℤ) : ℝ) / (Sc:ℝ) < w2) :
    ∀ ρ : ℝ, 0 < ρ → DecExactly (regPoly n ρ) N := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨el, eu⟩ := cos_encl n hn L m hm hsl hsh w1 w2 h3 h1 hw1 hw2
  have hco : co n = Real.cos (2 * Real.pi / n) := rfl
  rw [← hco] at el eu
  obtain ⟨g1, g2⟩ := greedy_of_check L hL (co n) el eu K hg
  rw [← hN]
  exact thm2_exact_of_greedy n (by omega) K g1 g2

theorem exact_7 : ∀ ρ : ℝ, 0 < ρ → DecExactly (regPoly 7 ρ) 21 := by
  refine exact_of_checks 7 (by norm_num) 623489801858733530525004884004 6 2 21 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) ?w1 ?w2 ?h3 ?h1 ?hw1 ?hw2
  case w1 => exact 0.5521
  case w2 => exact 1 - (3.1416 / 7) ^ 2 / 2
  case h3 =>
    have := Real.pi_gt_d4
    refine cos_up_big ?_ ?_
    · rw [le_div_iff₀ (by norm_num)]; push_cast; linarith
    · rw [div_le_iff₀ (by norm_num)]; push_cast; linarith [Real.pi_pos]
  case h1 =>
    have := Real.pi_lt_d4
    refine cos_low (by positivity) ?_
    push_cast
    linarith [div_le_div_of_nonneg_right this.le (show (0:ℝ) ≤ 7 by norm_num)]
  case hw1 => norm_num [Sc]
  case hw2 => norm_num [Sc]

theorem exact_8 : ∀ ρ : ℝ, 0 < ρ → DecExactly (regPoly 8 ρ) 24 := by
  refine exact_of_checks 8 (by norm_num) 707106781186547524400844362104 7 2 24 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) ?w1 ?w2 ?h3 ?h1 ?hw1 ?hw2
  case w1 => exact 0.5521
  case w2 => exact 1 - (3.1416 / 8) ^ 2 / 2
  case h3 =>
    have := Real.pi_gt_d4
    refine cos_up_big ?_ ?_
    · rw [le_div_iff₀ (by norm_num)]; push_cast; linarith
    · rw [div_le_iff₀ (by norm_num)]; push_cast; linarith [Real.pi_pos]
  case h1 =>
    have := Real.pi_lt_d4
    refine cos_low (by positivity) ?_
    push_cast
    linarith [div_le_div_of_nonneg_right this.le (show (0:ℝ) ≤ 8 by norm_num)]
  case hw1 => norm_num [Sc]
  case hw2 => norm_num [Sc]

theorem exact_9 : ∀ ρ : ℝ, 0 < ρ → DecExactly (regPoly 9 ρ) 36 := by
  refine exact_of_checks 9 (by norm_num) 766044443118978035202392650555 8 3 36 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) ?w1 ?w2 ?h3 ?h1 ?hw1 ?hw2
  case w1 => exact 0.5521
  case w2 => exact 1 - (3.1416 / 9) ^ 2 / 2
  case h3 =>
    have := Real.pi_gt_d4
    refine cos_up_big ?_ ?_
    · rw [le_div_iff₀ (by norm_num)]; push_cast; linarith
    · rw [div_le_iff₀ (by norm_num)]; push_cast; linarith [Real.pi_pos]
  case h1 =>
    have := Real.pi_lt_d4
    refine cos_low (by positivity) ?_
    push_cast
    linarith [div_le_div_of_nonneg_right this.le (show (0:ℝ) ≤ 9 by norm_num)]
  case hw1 => norm_num [Sc]
  case hw2 => norm_num [Sc]

theorem exact_10 : ∀ ρ : ℝ, 0 < ρ → DecExactly (regPoly 10 ρ) 50 := by
  refine exact_of_checks 10 (by norm_num) 809016994374947424102293417182 9 4 50 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) ?w1 ?w2 ?h3 ?h1 ?hw1 ?hw2
  case w1 => exact 1 - (9.4245 / 10) ^ 2 / 2 + (9.4245 / 10) ^ 4 * (5 / 96)
  case w2 => exact 1 - (3.1416 / 10) ^ 2 / 2
  case h3 =>
    have := Real.pi_gt_d4
    refine cos_up_small (by norm_num) (by norm_num) ?_ ?_
    · rw [le_div_iff₀ (by norm_num)]; push_cast; rw [div_mul_cancel₀ _ (by norm_num)]; linarith
    · push_cast; rw [div_le_iff₀ (by norm_num)]; linarith [Real.pi_pos]
  case h1 =>
    have := Real.pi_lt_d4
    refine cos_low (by positivity) ?_
    push_cast
    linarith [div_le_div_of_nonneg_right this.le (show (0:ℝ) ≤ 10 by norm_num)]
  case hw1 => norm_num [Sc]
  case hw2 => norm_num [Sc]

theorem exact_11 : ∀ ρ : ℝ, 0 < ρ → DecExactly (regPoly 11 ρ) 66 := by
  refine exact_of_checks 11 (by norm_num) 841253532831181168861811648919 10 5 66 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) ?w1 ?w2 ?h3 ?h1 ?hw1 ?hw2
  case w1 => exact 1 - (9.4245 / 11) ^ 2 / 2 + (9.4245 / 11) ^ 4 * (5 / 96)
  case w2 => exact 1 - (3.1416 / 11) ^ 2 / 2
  case h3 =>
    have := Real.pi_gt_d4
    refine cos_up_small (by norm_num) (by norm_num) ?_ ?_
    · rw [le_div_iff₀ (by norm_num)]; push_cast; rw [div_mul_cancel₀ _ (by norm_num)]; linarith
    · push_cast; rw [div_le_iff₀ (by norm_num)]; linarith [Real.pi_pos]
  case h1 =>
    have := Real.pi_lt_d4
    refine cos_low (by positivity) ?_
    push_cast
    linarith [div_le_div_of_nonneg_right this.le (show (0:ℝ) ≤ 11 by norm_num)]
  case hw1 => norm_num [Sc]
  case hw2 => norm_num [Sc]

theorem exact_12 : ∀ ρ : ℝ, 0 < ρ → DecExactly (regPoly 12 ρ) 84 := by
  refine exact_of_checks 12 (by norm_num) 866025403784438646763723170752 11 6 84 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) ?w1 ?w2 ?h3 ?h1 ?hw1 ?hw2
  case w1 => exact 1 - (9.4245 / 12) ^ 2 / 2 + (9.4245 / 12) ^ 4 * (5 / 96)
  case w2 => exact 1 - (3.1416 / 12) ^ 2 / 2
  case h3 =>
    have := Real.pi_gt_d4
    refine cos_up_small (by norm_num) (by norm_num) ?_ ?_
    · rw [le_div_iff₀ (by norm_num)]; push_cast; rw [div_mul_cancel₀ _ (by norm_num)]; linarith
    · push_cast; rw [div_le_iff₀ (by norm_num)]; linarith [Real.pi_pos]
  case h1 =>
    have := Real.pi_lt_d4
    refine cos_low (by positivity) ?_
    push_cast
    linarith [div_le_div_of_nonneg_right this.le (show (0:ℝ) ≤ 12 by norm_num)]
  case hw1 => norm_num [Sc]
  case hw2 => norm_num [Sc]

theorem exact_13 : ∀ ρ : ℝ, 0 < ρ → DecExactly (regPoly 13 ρ) 117 := by
  refine exact_of_checks 13 (by norm_num) 885456025653209895900375522015 12 8 117 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) ?w1 ?w2 ?h3 ?h1 ?hw1 ?hw2
  case w1 => exact 1 - (9.4245 / 13) ^ 2 / 2 + (9.4245 / 13) ^ 4 * (5 / 96)
  case w2 => exact 1 - (3.1416 / 13) ^ 2 / 2
  case h3 =>
    have := Real.pi_gt_d4
    refine cos_up_small (by norm_num) (by norm_num) ?_ ?_
    · rw [le_div_iff₀ (by norm_num)]; push_cast; rw [div_mul_cancel₀ _ (by norm_num)]; linarith
    · push_cast; rw [div_le_iff₀ (by norm_num)]; linarith [Real.pi_pos]
  case h1 =>
    have := Real.pi_lt_d4
    refine cos_low (by positivity) ?_
    push_cast
    linarith [div_le_div_of_nonneg_right this.le (show (0:ℝ) ≤ 13 by norm_num)]
  case hw1 => norm_num [Sc]
  case hw2 => norm_num [Sc]

theorem exact_14 : ∀ ρ : ℝ, 0 < ρ → DecExactly (regPoly 14 ρ) 154 := by
  refine exact_of_checks 14 (by norm_num) 900968867902419126236102319507 13 10 154 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) ?w1 ?w2 ?h3 ?h1 ?hw1 ?hw2
  case w1 => exact 1 - (9.4245 / 14) ^ 2 / 2 + (9.4245 / 14) ^ 4 * (5 / 96)
  case w2 => exact 1 - (3.1416 / 14) ^ 2 / 2
  case h3 =>
    have := Real.pi_gt_d4
    refine cos_up_small (by norm_num) (by norm_num) ?_ ?_
    · rw [le_div_iff₀ (by norm_num)]; push_cast; rw [div_mul_cancel₀ _ (by norm_num)]; linarith
    · push_cast; rw [div_le_iff₀ (by norm_num)]; linarith [Real.pi_pos]
  case h1 =>
    have := Real.pi_lt_d4
    refine cos_low (by positivity) ?_
    push_cast
    linarith [div_le_div_of_nonneg_right this.le (show (0:ℝ) ≤ 14 by norm_num)]
  case hw1 => norm_num [Sc]
  case hw2 => norm_num [Sc]

theorem exact_15 : ∀ ρ : ℝ, 0 < ρ → DecExactly (regPoly 15 ρ) 195 := by
  refine exact_of_checks 15 (by norm_num) 913545457642600895502127571985 14 12 195 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) ?w1 ?w2 ?h3 ?h1 ?hw1 ?hw2
  case w1 => exact 1 - (9.4245 / 15) ^ 2 / 2 + (9.4245 / 15) ^ 4 * (5 / 96)
  case w2 => exact 1 - (3.1416 / 15) ^ 2 / 2
  case h3 =>
    have := Real.pi_gt_d4
    refine cos_up_small (by norm_num) (by norm_num) ?_ ?_
    · rw [le_div_iff₀ (by norm_num)]; push_cast; rw [div_mul_cancel₀ _ (by norm_num)]; linarith
    · push_cast; rw [div_le_iff₀ (by norm_num)]; linarith [Real.pi_pos]
  case h1 =>
    have := Real.pi_lt_d4
    refine cos_low (by positivity) ?_
    push_cast
    linarith [div_le_div_of_nonneg_right this.le (show (0:ℝ) ≤ 15 by norm_num)]
  case hw1 => norm_num [Sc]
  case hw2 => norm_num [Sc]

theorem exact_16 : ∀ ρ : ℝ, 0 < ρ → DecExactly (regPoly 16 ρ) 272 := by
  refine exact_of_checks 16 (by norm_num) 923879532511286756128183189396 15 16 272 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) ?w1 ?w2 ?h3 ?h1 ?hw1 ?hw2
  case w1 => exact 1 - (9.4245 / 16) ^ 2 / 2 + (9.4245 / 16) ^ 4 * (5 / 96)
  case w2 => exact 1 - (3.1416 / 16) ^ 2 / 2
  case h3 =>
    have := Real.pi_gt_d4
    refine cos_up_small (by norm_num) (by norm_num) ?_ ?_
    · rw [le_div_iff₀ (by norm_num)]; push_cast; rw [div_mul_cancel₀ _ (by norm_num)]; linarith
    · push_cast; rw [div_le_iff₀ (by norm_num)]; linarith [Real.pi_pos]
  case h1 =>
    have := Real.pi_lt_d4
    refine cos_low (by positivity) ?_
    push_cast
    linarith [div_le_div_of_nonneg_right this.le (show (0:ℝ) ≤ 16 by norm_num)]
  case hw1 => norm_num [Sc]
  case hw2 => norm_num [Sc]

theorem exact_17 : ∀ ρ : ℝ, 0 < ρ → DecExactly (regPoly 17 ρ) 391 := by
  refine exact_of_checks 17 (by norm_num) 932472229404355804573115891821 16 22 391 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) ?w1 ?w2 ?h3 ?h1 ?hw1 ?hw2
  case w1 => exact 1 - (9.4245 / 17) ^ 2 / 2 + (9.4245 / 17) ^ 4 * (5 / 96)
  case w2 => exact 1 - (3.1416 / 17) ^ 2 / 2
  case h3 =>
    have := Real.pi_gt_d4
    refine cos_up_small (by norm_num) (by norm_num) ?_ ?_
    · rw [le_div_iff₀ (by norm_num)]; push_cast; rw [div_mul_cancel₀ _ (by norm_num)]; linarith
    · push_cast; rw [div_le_iff₀ (by norm_num)]; linarith [Real.pi_pos]
  case h1 =>
    have := Real.pi_lt_d4
    refine cos_low (by positivity) ?_
    push_cast
    linarith [div_le_div_of_nonneg_right this.le (show (0:ℝ) ≤ 17 by norm_num)]
  case hw1 => norm_num [Sc]
  case hw2 => norm_num [Sc]

theorem exact_18 : ∀ ρ : ℝ, 0 < ρ → DecExactly (regPoly 18 ρ) 684 := by
  refine exact_of_checks 18 (by norm_num) 939692620785908384054109277324 17 37 684 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) ?w1 ?w2 ?h3 ?h1 ?hw1 ?hw2
  case w1 => exact 1 - (9.4245 / 18) ^ 2 / 2 + (9.4245 / 18) ^ 4 * (5 / 96)
  case w2 => exact 1 - (3.1416 / 18) ^ 2 / 2
  case h3 =>
    have := Real.pi_gt_d4
    refine cos_up_small (by norm_num) (by norm_num) ?_ ?_
    · rw [le_div_iff₀ (by norm_num)]; push_cast; rw [div_mul_cancel₀ _ (by norm_num)]; linarith
    · push_cast; rw [div_le_iff₀ (by norm_num)]; linarith [Real.pi_pos]
  case h1 =>
    have := Real.pi_lt_d4
    refine cos_low (by positivity) ?_
    push_cast
    linarith [div_le_div_of_nonneg_right this.le (show (0:ℝ) ≤ 18 by norm_num)]
  case hw1 => norm_num [Sc]
  case hw2 => norm_num [Sc]

end Erdos634.Draft.Wk104
