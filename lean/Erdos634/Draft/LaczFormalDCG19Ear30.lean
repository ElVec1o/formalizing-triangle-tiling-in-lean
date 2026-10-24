-- Draft/LaczFormalDCG19Ear30.lean -- STEP G3a (helpers for the chord): `small_t` (small step stays positive), `line_case` (1-D position analysis on the line uw), `pt_eq_u`, `pt_eq_w`.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear18

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4

namespace Erdos634.Draft.LaczFormal4E

theorem small_t (a1 a2 b1 b2 : ℝ) (h1 : 0 < a1) (h2 : 0 < a2) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 0 < (1 - t) * a1 + t * b1 ∧ 0 < (1 - t) * a2 + t * b2 := by
  set t := min (1 / 2) (min (a1 / (|b1| + a1 + 1)) (a2 / (|b2| + a2 + 1))) with ht
  have hb1 := abs_nonneg b1
  have hb2 := abs_nonneg b2
  have d1 : 0 < |b1| + a1 + 1 := by positivity
  have d2 : 0 < |b2| + a2 + 1 := by positivity
  have t0 : 0 < t := lt_min (by norm_num) (lt_min (div_pos h1 d1) (div_pos h2 d2))
  have t1 : t ≤ 1 / 2 := min_le_left _ _
  have t2 : t ≤ a1 / (|b1| + a1 + 1) := le_trans (min_le_right _ _) (min_le_left _ _)
  have t3 : t ≤ a2 / (|b2| + a2 + 1) := le_trans (min_le_right _ _) (min_le_right _ _)
  rw [le_div_iff₀ d1] at t2
  rw [le_div_iff₀ d2] at t3
  refine ⟨t, t0, by linarith, ?_, ?_⟩
  · nlinarith [neg_abs_le b1, abs_nonneg b1]
  · nlinarith [neg_abs_le b2, abs_nonneg b2]

theorem line_case (A α β γ s : ℝ) (hA : 0 < A) (hγ0 : 0 < γ) (hγA : γ < A) (hz : γ = (1 - s) * α + s * β)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hα : α < 0 ∨ A < α ∨ α = A) (hβ : β < 0 ∨ A < β ∨ β = 0) (hnot : ¬ (α = A ∧ β = 0)) :
    (∃ su : ℝ, 0 ≤ su ∧ su ≤ 1 ∧ (1 - su) * α + su * β = 0 ∧ α ≠ 0 ∧ β ≠ 0) ∨
    (∃ sw : ℝ, 0 ≤ sw ∧ sw ≤ 1 ∧ (1 - sw) * α + sw * β = A ∧ α ≠ A ∧ β ≠ A) := by
  rcases hα with hα | hα | hα <;> rcases hβ with hβ | hβ | hβ
  · exfalso; nlinarith
  · have hd : 0 < β - α := by linarith
    left; refine ⟨-α / (β - α), div_nonneg (by linarith) hd.le, ?_, ?_, by linarith, by linarith⟩
    · rw [div_le_one hd]; linarith
    · field_simp; ring
  · exfalso; nlinarith
  · have hd : 0 < α - β := by linarith
    left; refine ⟨α / (α - β), div_nonneg (by linarith) hd.le, ?_, ?_, by linarith, by linarith⟩
    · rw [div_le_one hd]; linarith
    · field_simp; ring
  · exfalso; nlinarith
  · have hd : 0 < α - β := by linarith
    right; refine ⟨(α - A) / (α - β), div_nonneg (by linarith) hd.le, ?_, ?_, by linarith, by linarith⟩
    · rw [div_le_one hd]; linarith
    · field_simp; rw [hβ]; ring
  · have hd : 0 < α - β := by linarith
    left; refine ⟨α / (α - β), div_nonneg (by linarith) hd.le, ?_, ?_, by linarith, by linarith⟩
    · rw [div_le_one hd]; linarith
    · field_simp; ring
  · exfalso; nlinarith
  · exfalso; exact hnot ⟨hα, hβ⟩

theorem pt_eq_u (u v w x : Plane) (hA : 0 < oriP u v w) (h1 : oriP u v x = 0) (h3 : oriP w u x = 0) : x = u := by
  have hs := ori_sum u v w x
  have h2 : oriP v w x = oriP u v w := by linarith
  ext j; fin_cases j
  · have e : oriP u v w * x 0 = oriP v w x * u 0 + oriP w u x * v 0 + oriP u v x * w 0 := by unfold oriP; ring
    rw [h1, h3, h2] at e
    simp only [Fin.zero_eta]
    have : oriP u v w * (x 0 - u 0) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hA.ne'
    · linarith
  · have e : oriP u v w * x 1 = oriP v w x * u 1 + oriP w u x * v 1 + oriP u v x * w 1 := by unfold oriP; ring
    rw [h1, h3, h2] at e
    simp only [Fin.mk_one]
    have : oriP u v w * (x 1 - u 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hA.ne'
    · linarith

theorem pt_eq_w (u v w x : Plane) (hA : 0 < oriP u v w) (h2 : oriP v w x = 0) (h3 : oriP w u x = 0) : x = w := by
  have hs := ori_sum u v w x
  have h1 : oriP u v x = oriP u v w := by linarith
  ext j; fin_cases j
  · have e : oriP u v w * x 0 = oriP v w x * u 0 + oriP w u x * v 0 + oriP u v x * w 0 := by unfold oriP; ring
    rw [h2, h3, h1] at e
    simp only [Fin.zero_eta]
    have : oriP u v w * (x 0 - w 0) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hA.ne'
    · linarith
  · have e : oriP u v w * x 1 = oriP v w x * u 1 + oriP w u x * v 1 + oriP u v x * w 1 := by unfold oriP; ring
    rw [h2, h3, h1] at e
    simp only [Fin.mk_one]
    have : oriP u v w * (x 1 - w 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hA.ne'
    · linarith

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.line_case
#print axioms Erdos634.Draft.LaczFormal4E.pt_eq_u
