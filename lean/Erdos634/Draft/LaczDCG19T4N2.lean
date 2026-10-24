-- Draft/LaczDCG19T4N2.lean -- DCG 19 Thm 4, true-vertex form (step 2): a straight vertex of a simple loop lies strictly inside the chord of its two neighbours
--   (`between_of_ori`: oriP p q r = 0, p != q, q != r, [p,q] ∩ [q,r] = {q}  =>  q in [p,r]); orientation of a vertex moved along a chord.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczDCG19T4N1

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4

namespace Erdos634.Draft.LaczFormal4E

theorem between_of_ori (p q r : Plane) (hori : oriP p q r = 0) (hpq : p ≠ q) (hqr : q ≠ r)
    (hadj : segment ℝ p q ∩ segment ℝ q r = {q}) : q ∈ segment ℝ p r := by
  have hD : (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 ≠ 0 := by
    intro h
    apply hpq
    have h0 : q 0 - p 0 = 0 := by nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]
    have h1 : q 1 - p 1 = 0 := by nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]
    ext i; fin_cases i
    · simp; linarith
    · simp; linarith
  set t : ℝ := ((r 0 - p 0) * (q 0 - p 0) + (r 1 - p 1) * (q 1 - p 1)) / ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) with ht
  have hori' : (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) = 0 := hori
  have hr0 : r 0 = p 0 + t * (q 0 - p 0) := by
    rw [ht]; field_simp
    linear_combination (-(q 1 - p 1)) * hori'
  have hr1 : r 1 = p 1 + t * (q 1 - p 1) := by
    rw [ht]; field_simp
    linear_combination ((q 0 - p 0)) * hori'
  rcases le_or_gt 1 t with h1 | h1
  · have ht0 : t ≠ 0 := by positivity
    refine ⟨1 - 1 / t, 1 / t, ?_, by positivity, by ring, ?_⟩
    · rw [sub_nonneg, div_le_one (by positivity)]; exact h1
    · ext i; fin_cases i
      · simp [hr0]; field_simp; ring
      · simp [hr1]; field_simp; ring
  rcases le_or_gt t 0 with h2 | h2
  · exfalso
    have hmem : p ∈ segment ℝ q r := by
      refine ⟨-t / (1 - t), 1 / (1 - t), ?_, ?_, ?_, ?_⟩
      · exact div_nonneg (by linarith) (by linarith)
      · exact div_nonneg (by norm_num) (by linarith)
      · field_simp; ring
      · have : 1 - t ≠ 0 := by linarith
        ext i; fin_cases i
        · simp [hr0]; field_simp; ring
        · simp [hr1]; field_simp; ring
    have : p ∈ segment ℝ p q ∩ segment ℝ q r := ⟨left_mem_segment ℝ _ _, hmem⟩
    rw [hadj] at this
    exact hpq this
  · exfalso
    have hmem : r ∈ segment ℝ p q := by
      refine ⟨1 - t, t, by linarith, h2.le, by ring, ?_⟩
      ext i; fin_cases i
      · simp [hr0]; ring
      · simp [hr1]; ring
    have : r ∈ segment ℝ p q ∩ segment ℝ q r := ⟨hmem, right_mem_segment ℝ _ _⟩
    rw [hadj] at this
    exact hqr this.symm

/-- If `q = p + s (r - p)` then `oriP q r y = (1 - s) oriP p r y`. -/
theorem oriP_chord_first (p r y : Plane) (s : ℝ) : oriP (p + s • (r - p)) r y = (1 - s) * oriP p r y := by
  simp only [oriP, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring

/-- If `q = p + s (r - p)` then `oriP x p q = s * oriP x p r`. -/
theorem oriP_chord_last (x p r : Plane) (s : ℝ) : oriP x p (p + s • (r - p)) = s * oriP x p r := by
  simp only [oriP, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring

end Erdos634.Draft.LaczFormal4E
