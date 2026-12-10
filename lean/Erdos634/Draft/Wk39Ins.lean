import Erdos634.Draft.Wk39Path

/-!
# Wk39Ins: inserting a collinear vertex does not change the winding sum

NOTE / UNAUDITED.  Credit: M. Laczkovich, DCG 19 (1998), Lemma 7 (the points `U_1`, `U_2` of a reduction lie on the sides `V_{i-1}V_i`,
`V_{i+1}V_{i+2}`: the reduced polygon is the original one with `U_1`, `U_2` inserted as straight vertices, then a stretch replaced).

* `stepA_split`: for `u` on the segment `[a, b]` and `z` off `[a, b]`, `stepA z a u + stepA z u b = stepA z a b`.
* Negative control: the hypothesis `z ∉ [a, b]` cannot be dropped (`stepA_split_fails`).
-/

open scoped Classical
open Erdos634.Draft.LaczFormal.WN (ratio_mem_slitPlane)

namespace Erdos634.Draft.Wk39

theorem arg_nonpos_of_slit {w : ℂ} (hw : w ∈ Complex.slitPlane) (h : w.im ≤ 0) : Complex.arg w ≤ 0 := by
  rcases h.lt_or_eq with h | h
  · exact (Complex.arg_neg_iff.mpr h).le
  · have hre : 0 < w.re := by
      rcases Complex.mem_slitPlane_iff.mp hw with h' | h'
      · exact h'
      · exact absurd h h'
    exact (Complex.arg_eq_zero_iff.mpr ⟨hre.le, h⟩).le

theorem arg_add_core {c d ρ : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) (hcd : c * d = ρ) (k : ℤ)
    (hk : Complex.arg ρ - (Complex.arg c + Complex.arg d) = 2 * Real.pi * k)
    (lo : -(2 * Real.pi) < Complex.arg ρ - (Complex.arg c + Complex.arg d))
    (hi : Complex.arg ρ - (Complex.arg c + Complex.arg d) < 2 * Real.pi) :
    Complex.arg c + Complex.arg d = Complex.arg ρ := by
  have hpi := Real.pi_pos
  have hk1 : k < 1 := by
    by_contra h
    push Not at h
    have h' : (1 : ℝ) ≤ k := by exact_mod_cast h
    nlinarith [mul_nonneg (sub_nonneg.2 h') hpi.le]
  have hk2 : -1 < k := by
    by_contra h
    push Not at h
    have h' : (k : ℝ) ≤ -1 := by exact_mod_cast h
    nlinarith [mul_nonneg (sub_nonneg.2 h') hpi.le]
  have : k = 0 := by omega
  subst this
  simp at hk
  linarith

theorem arg_add_of_nonneg {c d ρ : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) (hcd : c * d = ρ)
    (hcs : c ∈ Complex.slitPlane) (hds : d ∈ Complex.slitPlane) (hρ : ρ ∈ Complex.slitPlane)
    (h1 : 0 ≤ c.im) (h2 : 0 ≤ d.im) (h3 : 0 ≤ ρ.im) :
    Complex.arg c + Complex.arg d = Complex.arg ρ := by
  have hang := Complex.arg_mul_coe_angle hc hd
  rw [hcd, ← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at hang
  obtain ⟨k, hk⟩ := hang
  have a1 := Complex.arg_nonneg_iff.mpr h1
  have a2 := Complex.arg_nonneg_iff.mpr h2
  have a3 := Complex.arg_nonneg_iff.mpr h3
  have b1 : Complex.arg c < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi c) (Complex.mem_slitPlane_iff_arg.mp hcs).1
  have b2 : Complex.arg d < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi d) (Complex.mem_slitPlane_iff_arg.mp hds).1
  have b3 : Complex.arg ρ < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi ρ) (Complex.mem_slitPlane_iff_arg.mp hρ).1
  exact arg_add_core hc hd hcd k hk (by linarith) (by linarith)

theorem arg_add_of_nonpos {c d ρ : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) (hcd : c * d = ρ)
    (hcs : c ∈ Complex.slitPlane) (hds : d ∈ Complex.slitPlane) (hρ : ρ ∈ Complex.slitPlane)
    (h1 : c.im ≤ 0) (h2 : d.im ≤ 0) (h3 : ρ.im ≤ 0) :
    Complex.arg c + Complex.arg d = Complex.arg ρ := by
  have hang := Complex.arg_mul_coe_angle hc hd
  rw [hcd, ← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at hang
  obtain ⟨k, hk⟩ := hang
  have a1 := arg_nonpos_of_slit hcs h1
  have a2 := arg_nonpos_of_slit hds h2
  have a3 := arg_nonpos_of_slit hρ h3
  have b1 := Complex.neg_pi_lt_arg c
  have b2 := Complex.neg_pi_lt_arg d
  have b3 := Complex.neg_pi_lt_arg ρ
  exact arg_add_core hc hd hcd k hk (by linarith) (by linarith)

theorem im_div_aux (s t : ℝ) (ρ c : ℂ) (hc : c = (s : ℂ) + (t : ℂ) * ρ) :
    (ρ / c).im = s * ρ.im / Complex.normSq c := by
  have hre : c.re = s + t * ρ.re := by rw [hc]; simp
  have him : c.im = t * ρ.im := by rw [hc]; simp
  rw [Complex.div_im, hre, him]
  ring

/-- **Collinear insertion.**  For `u ∈ [a, b]` and `z ∉ [a, b]` the arguments subtended by `a→u` and `u→b` add up to that of `a→b`. -/
theorem stepA_split {z a u b : ℂ} (hu : u ∈ segment ℝ a b) (hz : z ∉ segment ℝ a b) :
    stepA z a u + stepA z u b = stepA z a b := by
  have hsub1 : segment ℝ a u ⊆ segment ℝ a b := (convex_segment a b).segment_subset (left_mem_segment ℝ a b) hu
  have hsub2 : segment ℝ u b ⊆ segment ℝ a b := (convex_segment a b).segment_subset hu (right_mem_segment ℝ a b)
  have hcs := ratio_mem_slitPlane (a := a) (b := u) (z := z) (fun h => hz (hsub1 h))
  have hds := ratio_mem_slitPlane (a := u) (b := b) (z := z) (fun h => hz (hsub2 h))
  have hρ := ratio_mem_slitPlane hz
  have hc0 := Complex.slitPlane_ne_zero hcs
  have hd0 := Complex.slitPlane_ne_zero hds
  have hA : a - z ≠ 0 := fun h => hz (by rw [← sub_eq_zero.1 h]; exact left_mem_segment ℝ _ _)
  have hU : u - z ≠ 0 := fun h => hz (by rw [← sub_eq_zero.1 h]; exact hu)
  have hcd : ((u - z) / (a - z)) * ((b - z) / (u - z)) = (b - z) / (a - z) := by field_simp
  have hdc : (b - z) / (u - z) = ((b - z) / (a - z)) / ((u - z) / (a - z)) := by field_simp
  unfold stepA
  obtain ⟨s, t, hs, ht, hst, hut⟩ := hu
  have hu' : u - z = (s : ℂ) * (a - z) + (t : ℂ) * (b - z) := by
    have h1 : u = (s : ℂ) * a + (t : ℂ) * b := by
      rw [← hut]; simp [Complex.real_smul]
    have h2 : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
    rw [h1]
    linear_combination z * h2
  have hc : (u - z) / (a - z) = (s : ℂ) + (t : ℂ) * ((b - z) / (a - z)) := by
    rw [hu']; field_simp
  have hcim : ((u - z) / (a - z)).im = t * ((b - z) / (a - z)).im := by
    rw [hc]; simp
  have hdim : ((b - z) / (u - z)).im = s * ((b - z) / (a - z)).im / Complex.normSq ((u - z) / (a - z)) := by
    rw [hdc]; exact im_div_aux s t _ _ hc
  have hN := Complex.normSq_nonneg ((u - z) / (a - z))
  rcases le_total 0 ((b - z) / (a - z)).im with hp | hn
  · exact arg_add_of_nonneg hc0 hd0 hcd hcs hds hρ (by rw [hcim]; positivity)
      (by rw [hdim]; exact div_nonneg (mul_nonneg hs hp) hN) hp
  · exact arg_add_of_nonpos hc0 hd0 hcd hcs hds hρ (by rw [hcim]; nlinarith)
      (by rw [hdim]; exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hN) hn

/-- Negative control: with `z = u = 0` on the segment `[-1, 1]` the splitting fails (`0 + 0 ≠ π`). -/
theorem stepA_split_fails :
    ¬ (stepA 0 (-1) 0 + stepA 0 0 1 = stepA 0 (-1) 1) := by
  unfold stepA
  have e3 : ((1 : ℂ) - 0) / (-1 - 0) = -1 := by norm_num
  have e4 : ((0 : ℂ) - 0) / (-1 - 0) = 0 := by norm_num
  have e5 : ((1 : ℂ) - 0) / (0 - 0) = 0 := by norm_num
  rw [e3, e4, e5, Complex.arg_zero, Complex.arg_neg_one]
  have := Real.pi_pos
  intro h; linarith

end Erdos634.Draft.Wk39

#print axioms Erdos634.Draft.Wk39.stepA_split
#print axioms Erdos634.Draft.Wk39.stepA_split_fails
