-- Draft/LaczFormalDCG19Ear36.lean -- STEP D2: the DIAGONAL [v, x] of a nonempty ear.  x = v_t (2 ≤ t ≤ m+1) is a vertex of the closed ear triangle, distinct from u, w, and of maximal g3 = oriP w u · among the vertices
--   of the closed triangle.  Then every P-edge e_i (1 ≤ i ≤ m+1) meets the diagonal [v,x] at most at x.  (`edge_miss_level` for the level halfway between g3 x and g3 z.)
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear35
import Erdos634.Draft.LaczFormalDCG19Ear29

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

theorem diag_inter {m : ℕ} (P : SimpleLoop (m + 3)) (hA : 0 < oriP (VNL P (m + 2)) (VNL P 0) (VNL P 1))
    (t : ℕ) (ht1 : 2 ≤ t) (ht2 : t ≤ m + 1)
    (hxT : ¬ OutTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) (VNL P t))
    (hxu : VNL P t ≠ VNL P (m + 2)) (hxw : VNL P t ≠ VNL P 1)
    (hmax : ∀ s : ℕ, 2 ≤ s → s ≤ m + 1 → OutTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) (VNL P s) ∨
      oriP (VNL P 1) (VNL P (m + 2)) (VNL P s) ≤ oriP (VNL P 1) (VNL P (m + 2)) (VNL P t))
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ m + 1) :
    ∀ z ∈ segment ℝ (VNL P i) (VNL P (i + 1)), z ∈ segment ℝ (VNL P 0) (VNL P t) → z = VNL P t := by
  intro z hz hzd
  set u := VNL P (m + 2) with hu
  set v := VNL P 0 with hv
  set w := VNL P 1 with hw
  set x := VNL P t with hx
  have hf := edge_factsL P i hi1 hi2
  have hft := edge_factsL P t (by omega) (by omega)
  have hsum := ori_sum u v w x
  unfold OutTri at hxT
  push Not at hxT
  obtain ⟨x1, x2, x3⟩ := hxT
  -- x is strictly inside the two side lines
  have hxg1 : 0 < oriP u v x := by
    rcases lt_or_eq_of_le x1 with h | h
    · exact h
    · exfalso
      have hxs := side_uv u v w x hA h.symm x2 x3
      have := hft.2.2.1 x (left_mem_segment ℝ _ _) hxs
      exact hxu this
  have hxg2 : 0 < oriP v w x := by
    rcases lt_or_eq_of_le x2 with h | h
    · exact h
    · exfalso
      have hxs := side_vw u v w x hA x1 h.symm x3
      have := hft.2.2.2 x (left_mem_segment ℝ _ _) hxs
      exact hxw this
  have hg3v : oriP w u v = oriP u v w := by rw [oriP_cyc, oriP_cyc]
  have hxA : oriP w u x < oriP u v w := by linarith
  -- parametrize z on the diagonal
  rw [segment_eq_image'] at hzd
  obtain ⟨τ, ⟨τ0, τ1⟩, hzτ⟩ := hzd
  by_cases hτ1 : τ = 1
  · rw [← hzτ, hτ1]; simp
  exfalso
  have hτlt : τ < 1 := lt_of_le_of_ne τ1 hτ1
  have g1v : oriP u v v = 0 := oriP_self_right _ _
  have g2v : oriP v w v = 0 := oriP_self_left _ _
  have e1 : oriP u v z = τ * oriP u v x := by rw [← hzτ, oriP_seg, g1v]; ring
  have e2 : oriP v w z = τ * oriP v w x := by rw [← hzτ, oriP_seg, g2v]; ring
  have e3 : oriP w u z = (1 - τ) * oriP u v w + τ * oriP w u x := by rw [← hzτ, oriP_seg, hg3v]
  rcases eq_or_lt_of_le τ0 with hτ0 | hτ0
  · -- z = v
    have hzv : z = v := by rw [← hzτ, ← hτ0]; simp
    rw [hzv] at hz
    by_cases hi : 2 ≤ i
    · exact Set.disjoint_left.mp (dis_firstL P i hi hi2) hz (left_mem_segment ℝ _ _)
    · have : i = 1 := by omega
      subst this
      have := hf.2.2.2 v hz (left_mem_segment ℝ _ _)
      rw [this, oriP_self_right] at hA; exact lt_irrefl _ hA
  · -- 0 < τ < 1 : the level argument
    have hz1 : 0 < oriP u v z := by rw [e1]; exact mul_pos hτ0 hxg1
    have hz2 : 0 < oriP v w z := by rw [e2]; exact mul_pos hτ0 hxg2
    have hx0 : 0 ≤ oriP w u x := x3
    have hzc : oriP w u x < oriP w u z := by rw [e3]; nlinarith [mul_pos (sub_pos.2 hτlt) (sub_pos.2 hxA)]
    -- level
    set A := oriP u v w with hAdef
    set lev := (oriP w u x + oriP w u z) / 2 with hlev
    have hlevlt : lev < A := by
      have : oriP w u z < A := by rw [e3]; nlinarith [mul_pos hτ0 (sub_pos.2 hxA)]
      rw [hlev]; linarith
    have hlevpos : 0 < lev := by rw [hlev]; linarith
    set l := 1 - lev / A with hl
    have hl0 : 0 < l := by rw [hl]; have := div_lt_one hA |>.mpr hlevlt; linarith
    have hl1 : l < 1 := by rw [hl]; have := div_pos hlevpos hA; linarith
    have hlA : (1 - l) * A = lev := by rw [hl]; field_simp; ring
    have hend : ∀ s : ℕ, 1 ≤ s → s ≤ m + 2 → (OutTri u v w (VNL P s) ∨ oriP w u (VNL P s) < (1 - l) * A) := by
      intro s hs1 hs2
      rw [hlA]
      by_cases h1 : s = 1
      · right; subst h1; rw [← hw, oriP_self_left]; exact hlevpos
      by_cases h2 : s = m + 2
      · right; rw [h2, ← hu, oriP_self_right]; exact hlevpos
      rcases hmax s (by omega) (by omega) with h | h
      · left; exact h
      · right; rw [hlev]; linarith
    have hmiss := edge_miss_level u v w (VNL P i) (VNL P (i + 1)) hA l hl0 hl1 (hend i hi1 (by omega)) (hend (i + 1) (by omega) (by omega))
      hf.2.2.1 hf.2.2.2 z hz ⟨hz1, hz2, by rw [e3]; nlinarith [mul_pos hτ0 (sub_pos.2 hxA), mul_pos (sub_pos.2 hτlt) (sub_pos.2 hxA)]⟩
    rw [hlA] at hmiss
    rw [hlev] at hmiss
    linarith

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.diag_inter
