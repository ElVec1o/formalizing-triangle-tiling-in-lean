-- Draft/LaczFormalDCG19Ear3.lean -- STEP B2a of `thm4_simple_polygon`: HORIZONTAL local constancy of the even-odd parity.
--   If the closed horizontal segment from x to y (same height, x 0 ≤ y 0) contains no boundary point, then every edge has the same crossing value at x and at y,
--   hence `par x = par y`.  (Vertical moves, B2b, are the remaining part of B2.)
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear2

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4

namespace Erdos634.Draft.LaczFormal4E

theorem crossc_horiz (a b x y : Plane) (hy : x 1 = y 1) (hxy : x 0 ≤ y 0)
    (h : ∀ z ∈ segment ℝ a b, ¬ (z 1 = x 1 ∧ x 0 ≤ z 0 ∧ z 0 ≤ y 0)) : crossc a b x = crossc a b y := by
  unfold crossc
  rw [← hy]
  by_cases hf : (a 1 ≤ x 1) ≠ (b 1 ≤ x 1)
  · have hne : b 1 - a 1 ≠ 0 := by
      intro h0; apply hf; have : a 1 = b 1 := by linarith
      rw [this]
    set c := a 0 + (x 1 - a 1) * (b 0 - a 0) / (b 1 - a 1) with hc
    -- the crossing point lies on the segment
    have hmem : ∃ z ∈ segment ℝ a b, z 1 = x 1 ∧ z 0 = c := by
      refine ⟨a + ((x 1 - a 1) / (b 1 - a 1)) • (b - a), ?_, ?_, ?_⟩
      · rw [segment_eq_image']
        refine ⟨(x 1 - a 1) / (b 1 - a 1), ⟨?_, ?_⟩, rfl⟩
        · by_cases ha : a 1 ≤ x 1
          · have hb : ¬ b 1 ≤ x 1 := fun hb => hf (by simp [ha, hb])
            have : 0 < b 1 - a 1 := by linarith [not_le.mp hb]
            exact div_nonneg (by linarith) this.le
          · have hb : b 1 ≤ x 1 := by by_contra hb; exact hf (by simp [ha, hb])
            have : b 1 - a 1 < 0 := by linarith [not_le.mp ha]
            exact div_nonneg_of_nonpos (by linarith [not_le.mp ha]) this.le
        · by_cases ha : a 1 ≤ x 1
          · have hb : ¬ b 1 ≤ x 1 := fun hb => hf (by simp [ha, hb])
            have : 0 < b 1 - a 1 := by linarith [not_le.mp hb]
            rw [div_le_one this]; linarith [not_le.mp hb]
          · have hb : b 1 ≤ x 1 := by by_contra hb; exact hf (by simp [ha, hb])
            have : b 1 - a 1 < 0 := by linarith [not_le.mp ha]
            rw [div_le_one_of_neg this]; linarith [not_le.mp ha]
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hc]
        ring
    obtain ⟨z, hz, hz1, hz0⟩ := hmem
    have := h z hz
    simp only [hf, true_and, ne_eq, not_true_eq_false, not_false_eq_true]
    by_cases h1 : x 0 < c
    · have h2 : y 0 < c := by
        by_contra h2; exact this ⟨hz1, by rw [hz0]; exact h1.le, by rw [hz0]; linarith [not_lt.mp h2]⟩
      simp [h1, h2, hf, ← hc]
    · have h2 : ¬ y 0 < c := by
        intro h2; linarith [not_lt.mp h1]
      simp [h1, h2, hf, ← hc]
  · simp [hf]

theorem par_horiz {n : ℕ} [NeZero n] (P : SimplePoly n) (x y : Plane) (hy : x 1 = y 1) (hxy : x 0 ≤ y 0)
    (h : ∀ z ∈ P.boundary, ¬ (z 1 = x 1 ∧ x 0 ≤ z 0 ∧ z 0 ≤ y 0)) : P.par x = P.par y := by
  unfold SimplePoly.par
  refine Finset.sum_congr rfl (fun i _ => crossc_horiz _ _ x y hy hxy (fun z hz => h z ?_))
  exact Set.mem_iUnion.mpr ⟨i, hz⟩

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.crossc_horiz
#print axioms Erdos634.Draft.LaczFormal4E.par_horiz
