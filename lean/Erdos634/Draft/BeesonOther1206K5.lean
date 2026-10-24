import Mathlib
import Erdos634.Draft.BeesonOther1206K2
import Erdos634.Draft.BeesonOther1206K3
import Erdos634.Draft.BeesonOther1206K4

/-!
# Beeson TT-II (arXiv 1206.2230), Section 7.2: the `d` matrix of a real dissection satisfies (18), (20), (21), (23)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.2230 Section 7.2), Beeson-Rosu (side-chain layer), Laczkovich, Zhang, Herdt, Rosu, Paliy.

`tt2_dmat18_full`: for a real `N`-dissection with the Section 7.2 angles (`3 alpha + 2 beta = pi`, `alpha < beta`, i.e. `a < b < c`), there are natural
numbers `p d e g m f h l r` (the `d` matrix; `e, f, r >= 1` by Lemma 9) and `lam > 0` with, writing `s = 2 sin(alpha/2)`:
rows (18); `a = s c`, `b = (1 - s^2) c`, `2 cos alpha = 2 - s^2`; `lam^2 (2 - s^2) = N`; the polynomials `F, H` of Lemma 15 and `K` (20) vanish at `s`;
equation (21) and equation (23) hold for `lam`.  Nothing here assumes `sin(alpha/2)` irrational; the hypotheses are witnessed by the 63-tiling (`dmat18_full_on_63`).
-/

namespace Erdos634.Draft.BeesonOther1206K5

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Draft.BeesonOther1206K4

theorem tt2_dmat18_full {N : ℕ} (hN : 0 < N) (D : CongruentDissection N) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (h : 3 * α + 2 * β = Real.pi)
    (hm0 : D.model.angleAt 0 = α) (hm1 : D.model.angleAt 1 = β) (hm2 : D.model.angleAt 2 = Real.pi - α - β)
    (ht0 : D.target.angleAt 0 = 2 * α) (ht1 : D.target.angleAt 1 = β) (ht2 : D.target.angleAt 2 = α + β)
    (hab : dist (D.model.pts 1) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 2))
    (hbc : dist (D.model.pts 0) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 1)) :
    ∃ (p d e g m f h' l r : ℕ) (lam s a b c : ℝ), 0 < lam ∧ 1 ≤ e ∧ 1 ≤ f ∧ 1 ≤ r ∧ 0 < c ∧
      s = 2 * Real.sin (α / 2) ∧ a = s * c ∧ b = (1 - s ^ 2) * c ∧ 2 * Real.cos α = 2 - s ^ 2 ∧
      p * a + d * b + e * c = lam * (a * (2 - s ^ 2)) ∧ g * a + m * b + f * c = lam * b ∧ h' * a + l * b + r * c = lam * c ∧
      lam ^ 2 * (2 - s ^ 2) = N ∧
      (l * s ^ 5 - h' * s ^ 4 - (3 * l + r) * s ^ 3 + (d + 2 * h') * s ^ 2 + (2 * l + 2 * r - p) * s - (e + d) = (0 : ℝ)) ∧
      (l * s ^ 4 - h' * s ^ 3 + (m - 2 * l - r) * s ^ 2 + (h' - g) * s + l + r - m - f = (0 : ℝ)) ∧
      ((l + m) * s ^ 3 - (d + g + h') * s ^ 2 - (f + m + l + r - p) * s + (d + e) = (0 : ℝ)) ∧
      p * lam ^ 3 + (-p * (m + r) + e * h' + d * g - N) * lam ^ 2
        + ((p * (m * r - f * l) - d * (g * r - f * h') + e * (g * l - m * h')) + N * (m + r)) * lam
        - N * (m * r - l * f) = 0 ∧
      (g + h') * lam ^ 3 + (g * l - h' * m + h' * f - g * r) * lam ^ 2 - N * h' * lam - N * (g * l - h' * m) = 0 := by
  obtain ⟨p, d, e, g, m, f, h', l, r, lam, hl, he, hf, hr, hX, hY, hZ, hXl, hYl, hZl⟩ :=
    Erdos634.Draft.BeesonOther1206K2.tt2_dmat18 hN D α β hα hβ h hm0 hm1 hm2 ht0 ht1 ht2 hab hbc
  obtain ⟨l1, l2, l3, l4⟩ := Erdos634.Draft.BeesonOther1206H3.tt2_l13 α β h
  set a := dist (D.model.pts 1) (D.model.pts 2) with ha
  set b := dist (D.model.pts 0) (D.model.pts 2) with hb
  set c := dist (D.model.pts 0) (D.model.pts 1) with hc
  set s := 2 * Real.sin (α / 2) with hs
  have hαπ : α < Real.pi := by linarith
  have hβπ : β < Real.pi := by linarith
  have sα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα hαπ
  have sβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ hβπ
  have sγ : 0 < Real.sin (Real.pi - α - β) := by
    rw [l1]; apply Real.cos_pos_of_mem_Ioo; constructor <;> linarith
  have hc0 : 0 < c := by linarith [dist_nonneg (x := D.model.pts 1) (y := D.model.pts 2)]
  have hb0 : 0 < b := by linarith [dist_nonneg (x := D.model.pts 1) (y := D.model.pts 2)]
  -- model law of sines
  have M01 := Erdos634.Draft.RSBArea.law_sines D.model 0 1
  have M12 := Erdos634.Draft.RSBArea.law_sines D.model 1 2
  have o0 : D.model.oppLen 0 = a := rfl
  have o1 : D.model.oppLen 1 = b := by
    show dist (D.model.pts 2) (D.model.pts 0) = _; exact dist_comm _ _
  have o2 : D.model.oppLen 2 = c := rfl
  rw [o0, o1, hm1, hm0] at M01
  rw [o1, o2, hm2, hm1] at M12
  have hasg : a * Real.sin (Real.pi - α - β) = c * Real.sin α := by
    have : (a * Real.sin (Real.pi - α - β) - c * Real.sin α) * Real.sin β = 0 := by
      linear_combination Real.sin (Real.pi - α - β) * M01 + Real.sin α * M12
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · exact absurd h1 sβ.ne'
  have ha_s : a = s * c := by
    apply mul_right_cancel₀ sγ.ne'
    linear_combination hasg + c * l2
  have hb_s : b = (1 - s ^ 2) * c := by
    apply mul_right_cancel₀ sγ.ne'
    linear_combination M12 + c * l3
  have ha0 : 0 < a := by
    have : 0 < a * Real.sin (Real.pi - α - β) := by rw [hasg]; positivity
    exact pos_of_mul_pos_left this sγ.le |> fun x => x
  -- area equation at the vertex of the angle 2 alpha
  obtain ⟨-, -, -, -, -, -, -, -, harea⟩ := Erdos634.Draft.BeesonOther1206H.tt2_area_dmatrix hN D 0 hab hbc
  have e1 : (0 : Fin 3) + 1 = 1 := rfl
  have e2 : (0 : Fin 3) + 2 = 2 := rfl
  have e3 : (2 : Fin 3) + 1 = 0 := rfl
  rw [e1, e2, e3, hm2, ht0] at harea
  have hY' : dist (D.target.pts 2) (D.target.pts 0) = lam * b := hYl
  have hZ' : dist (D.target.pts 0) (D.target.pts 1) = lam * c := hZl
  rw [hY', hZ', Real.sin_two_mul] at harea
  have key : ((N : ℝ) - lam ^ 2 * (2 * Real.cos α)) * (b * c * Real.sin α) = 0 := by
    linear_combination harea - (N : ℝ) * b * hasg
  have hNe : (N : ℝ) = lam ^ 2 * (2 * Real.cos α) := by
    rcases mul_eq_zero.1 key with h1 | h1
    · linarith
    · exact absurd h1 (by positivity)
  have hNs : lam ^ 2 * (2 - s ^ 2) = N := by rw [← l4]; exact hNe.symm
  have R1 : (p : ℝ) * a + d * b + e * c = lam * (a * (2 - s ^ 2)) := by rw [← hX, hXl, l4]
  have R2 : (g : ℝ) * a + m * b + f * c = lam * b := by rw [← hY, hYl]
  have R3 : (h' : ℝ) * a + l * b + r * c = lam * c := by rw [← hZ, hZl]
  obtain ⟨F1, H1, K1⟩ := tt2_l15_FHK s a b c lam (2 - s ^ 2) p d e g m f h' l r hc0.ne' ha_s hb_s rfl R1 R2 R3
  have E21 := tt2_eq21 a b c lam (2 - s ^ 2) N p d e g m f h' l r ha0.ne' R1 R2 R3 hNs
  have E23 := tt2_eq23 b c lam (2 - s ^ 2) N g m f h' l r a hc0.ne' (by rw [hb_s]; ring) R2 R3 hNs
  exact ⟨p, d, e, g, m, f, h', l, r, lam, s, a, b, c, hl, he, hf, hr, hc0, rfl, ha_s, hb_s, l4, R1, R2, R3, hNs, F1, H1, K1, E21, E23⟩

#print axioms tt2_dmat18_full

/-- Non-vacuity: the hypotheses of `tt2_dmat18_full` hold on the 63-tiling, so its conclusion (including (20), (21), (23)) holds there. -/
theorem dmat18_full_on_63 :
    ∃ (D : CongruentDissection 63) (p d e g m f h' l r : ℕ) (lam s : ℝ), 0 < lam ∧ 1 ≤ e ∧ 1 ≤ f ∧ 1 ≤ r ∧
      lam ^ 2 * (2 - s ^ 2) = 63 ∧
      ((l + m) * s ^ 3 - (d + g + h') * s ^ 2 - (f + m + l + r - p) * s + (d + e) = (0 : ℝ)) := by
  obtain ⟨D, α, β, hα, hβ, h, h0, h1, h2, t0, t1, t2, hab, hbc⟩ := Erdos634.Draft.BeesonOther1206K3.dmat18_witness_63
  obtain ⟨p, d, e, g, m, f, h', l, r, lam, s, -, -, -, hl, he, hf, hr, -, -, -, -, -, -, -, -, hN, -, -, hK, -, -⟩ :=
    tt2_dmat18_full (by norm_num) D α β hα hβ h h0 h1 h2 t0 t1 t2 hab hbc
  exact ⟨D, p, d, e, g, m, f, h', l, r, lam, s, hl, he, hf, hr, by exact_mod_cast hN, hK⟩

#print axioms dmat18_full_on_63

end Erdos634.Draft.BeesonOther1206K5
