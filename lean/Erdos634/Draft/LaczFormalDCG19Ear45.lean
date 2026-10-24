-- Draft/LaczFormalDCG19Ear45.lean -- STEP D4c: NONDEGENERACY at a lexicographically minimal vertex.  If vertex 0 of a SimpleLoop on Fin (m+3), m ≥ 1, is lexicographically minimal (x0, then x1),
--   then its two neighbours are not collinear with it: oriP u v w ≠ 0 (otherwise one of the edges [u,v], [v,w] would contain the other's far endpoint, contradicting `adj`).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear44

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

theorem lexpos_collinear (a0 a1 b0 b1 : ℝ) (ha : 0 < a0 ∨ (a0 = 0 ∧ 0 < a1)) (hb : 0 < b0 ∨ (b0 = 0 ∧ 0 < b1))
    (hc : a0 * b1 - a1 * b0 = 0) : ∃ l : ℝ, 0 < l ∧ b0 = l * a0 ∧ b1 = l * a1 := by
  rcases ha with ha | ⟨ha0, ha1⟩
  · have hb0 : 0 < b0 := by
      rcases hb with hb | ⟨hb0, hb1⟩
      · exact hb
      · exfalso; rw [hb0] at hc; nlinarith
    refine ⟨b0 / a0, div_pos hb0 ha, by field_simp, ?_⟩
    field_simp; linarith
  · have hb0 : b0 = 0 := by
      rw [ha0] at hc; nlinarith
    have hb1 : 0 < b1 := by
      rcases hb with hb | ⟨_, hb1⟩
      · linarith
      · exact hb1
    refine ⟨b1 / a1, div_pos hb1 ha1, ?_, by field_simp⟩
    rw [hb0, ha0]; ring

theorem nondeg_lexmin {m : ℕ} (P : SimpleLoop (m + 3)) (hm : 1 ≤ m)
    (hlex : ∀ j : ℕ, j < m + 3 → (VNL P 0) 0 < (VNL P j) 0 ∨ ((VNL P 0) 0 = (VNL P j) 0 ∧ (VNL P 0) 1 ≤ (VNL P j) 1)) :
    oriP (VNL P (m + 2)) (VNL P 0) (VNL P 1) ≠ 0 := by
  intro hA
  set u := VNL P (m + 2) with hu
  set v := VNL P 0 with hv
  set w := VNL P 1 with hw
  have huv : u ≠ v := fun h => by
    have := VNL_inj P hm (m + 2) 0 (by omega) (by omega) h; omega
  have hwv : w ≠ v := fun h => by
    have := VNL_inj P hm 1 0 (by omega) (by omega) h; omega
  have lexstrict : ∀ y : Plane, y ≠ v → (v 0 < y 0 ∨ (v 0 = y 0 ∧ v 1 ≤ y 1)) → (0 < y 0 - v 0 ∨ (y 0 - v 0 = 0 ∧ 0 < y 1 - v 1)) := by
    intro y hy h
    rcases h with h | ⟨h0, h1⟩
    · left; linarith
    · right
      refine ⟨by linarith, ?_⟩
      rcases lt_or_eq_of_le h1 with h1 | h1
      · linarith
      · exfalso; apply hy; ext j; fin_cases j
        · simp only [Fin.zero_eta]; linarith
        · simp only [Fin.mk_one]; linarith
  have ha := lexstrict u huv (hlex (m + 2) (by omega))
  have hb := lexstrict w hwv (hlex 1 (by omega))
  have hc : (u 0 - v 0) * (w 1 - v 1) - (u 1 - v 1) * (w 0 - v 0) = 0 := by
    unfold oriP at hA; nlinarith [hA]
  obtain ⟨l, hl, hb0, hb1⟩ := lexpos_collinear _ _ _ _ ha hb hc
  have hadj : segment ℝ u v ∩ segment ℝ v w = {v} := by
    have := adj_edgesL P (m + 2)
    have e1 : VNL P (m + 2 + 1) = v := by rw [show m + 2 + 1 = m + 3 from rfl, VNL_m3]
    have e2 : VNL P (m + 2 + 2) = w := by
      have := VNL_per P 1
      rw [show m + 2 + 2 = 1 + (m + 3) by ring, this]
    rw [e1, e2] at this; exact this
  rcases le_or_gt l 1 with hl1 | hl1
  · -- w = l u + (1-l) v lies on [u,v]
    have hmem : w ∈ segment ℝ u v := ⟨l, 1 - l, hl.le, by linarith, by ring, by
      ext j; fin_cases j
      · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
      · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith⟩
    have : w ∈ segment ℝ u v ∩ segment ℝ v w := ⟨hmem, right_mem_segment ℝ _ _⟩
    rw [hadj] at this; exact hwv this
  · -- u = (1/l) w + (1 - 1/l) v lies on [v,w]
    have hl0 : l ≠ 0 := hl.ne'
    have hmem : u ∈ segment ℝ v w := ⟨1 - 1 / l, 1 / l, by
        have : 1 / l < 1 := (div_lt_one hl).mpr hl1
        linarith, by positivity, by ring, by
      ext j; fin_cases j
      · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; linarith
      · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; linarith⟩
    have : u ∈ segment ℝ u v ∩ segment ℝ v w := ⟨left_mem_segment ℝ _ _, hmem⟩
    rw [hadj] at this; exact huv this

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.nondeg_lexmin
