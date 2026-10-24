-- Draft/LaczFormalDCG19Ear31.lean -- STEP G3b: `chord_meet`.  An edge [p,r] whose endpoints are outside the closed ear triangle (or p = w, r = u) and which touches the sides uv, vw only
--   at permitted vertices meets the chord [u,w] only at its shared endpoint: (p = w ∧ z = w) or (r = u ∧ z = u).  Transversal case: small step into the open triangle contradicts
--   `seg_miss_openTri`; collinear case: 1-D position analysis (`line_case`) forces u or w onto the edge.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear30

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4

namespace Erdos634.Draft.LaczFormal4E

theorem chord_meet (u v w p r z : Plane) (hA : 0 < oriP u v w)
    (hp : p = w ∨ OutTri u v w p) (hr : r = u ∨ OutTri u v w r) (hnot : ¬ (p = w ∧ r = u))
    (hU : u ∈ segment ℝ p r → p = u ∨ r = u) (hW : w ∈ segment ℝ p r → p = w ∨ r = w)
    (hUV : ∀ z ∈ segment ℝ p r, z ∈ segment ℝ u v → z = u) (hVW : ∀ z ∈ segment ℝ p r, z ∈ segment ℝ v w → z = w)
    (hz1 : z ∈ segment ℝ p r) (hz2 : z ∈ segment ℝ u w) : (p = w ∧ z = w) ∨ (r = u ∧ z = u) := by
  have hmiss := seg_miss_openTri u v w p r hA hp hr hU hW hUV hVW
  have hsum := ori_sum u v w
  have vu1 : oriP u v u = 0 := oriP_self_left _ _
  have vu2 : oriP v w u = oriP u v w := oriP_cyc _ _ _
  have vu3 : oriP w u u = 0 := oriP_self_right _ _
  have vw2 : oriP v w w = 0 := oriP_self_right _ _
  have vw3 : oriP w u w = 0 := oriP_self_left _ _
  have huw : u ≠ w := by intro h; rw [← h, oriP_self_left] at hA; exact lt_irrefl _ hA
  have outn : ∀ x, OutTri u v w x → x ≠ u ∧ x ≠ w := by
    intro x hx; constructor <;> (intro h; subst h; rcases hx with h | h | h <;> linarith)
  rw [segment_eq_image'] at hz2
  obtain ⟨τ, ⟨t0, t1⟩, hzτ⟩ := hz2
  have hz3 : oriP w u z = 0 := by rw [← hzτ, oriP_seg, vu3, vw3]; ring
  have hz1' : oriP u v z = τ * oriP u v w := by rw [← hzτ, oriP_seg, vu1]; ring
  have hz2' : oriP v w z = (1 - τ) * oriP u v w := by rw [← hzτ, oriP_seg, vu2, vw2]; ring
  by_cases hτ0 : τ = 0
  · right
    have hz : z = u := by rw [← hzτ, hτ0]; simp
    have hu : u ∈ segment ℝ p r := hz ▸ hz1
    rcases hU hu with h | h
    · exfalso
      rcases hp with h' | h'
      · exact huw (h.symm.trans h')
      · exact (outn p h').1 h
    · exact ⟨h, hz⟩
  by_cases hτ1 : τ = 1
  · left
    have hz : z = w := by rw [← hzτ, hτ1]; simp
    have hw : w ∈ segment ℝ p r := hz ▸ hz1
    rcases hW hw with h | h
    · exact ⟨h, hz⟩
    · exfalso
      rcases hr with h' | h'
      · exact huw (h'.symm.trans h)
      · exact (outn r h').2 h
  exfalso
  have hτpos : 0 < τ := lt_of_le_of_ne t0 (Ne.symm hτ0)
  have hτlt : τ < 1 := lt_of_le_of_ne t1 hτ1
  have g1z : 0 < oriP u v z := by rw [hz1']; exact mul_pos hτpos hA
  have g2z : 0 < oriP v w z := by rw [hz2']; exact mul_pos (by linarith) hA
  have hzOut : ¬ OutTri u v w z := by rintro (h | h | h) <;> linarith
  have zw0 : z ≠ w := by intro h; rw [h, vw2] at g2z; exact lt_irrefl _ g2z
  have zu0 : z ≠ u := by intro h; rw [h, vu1] at g1z; exact lt_irrefl _ g1z
  have zp : z ≠ p := by
    intro h; rcases hp with h' | h'
    · exact zw0 (h.trans h')
    · exact hzOut (h ▸ h')
  have zr : z ≠ r := by
    intro h; rcases hr with h' | h'
    · exact zu0 (h.trans h')
    · exact hzOut (h ▸ h')
  have hz1c := hz1
  rw [segment_eq_image'] at hz1
  obtain ⟨s, ⟨s0, s1⟩, hzs⟩ := hz1
  have hsne0 : s ≠ 0 := by intro h; apply zp; rw [← hzs, h]; simp
  have hsne1 : s ≠ 1 := by intro h; apply zr; rw [← hzs, h]; simp
  have hspos : 0 < s := lt_of_le_of_ne s0 (Ne.symm hsne0)
  have hslt : s < 1 := lt_of_le_of_ne s1 hsne1
  have e3 : oriP w u z = (1 - s) * oriP w u p + s * oriP w u r := by rw [← hzs, oriP_seg]
  have e1 : oriP u v z = (1 - s) * oriP u v p + s * oriP u v r := by rw [← hzs, oriP_seg]
  have sp := ori_sum u v w p
  have sr := ori_sum u v w r
  by_cases hc : oriP w u p = oriP w u r
  · have g3r : oriP w u r = 0 := by rw [hz3, hc] at e3; nlinarith
    have g3p : oriP w u p = 0 := by rw [hc]; exact g3r
    have hα : oriP u v p < 0 ∨ oriP u v w < oriP u v p ∨ oriP u v p = oriP u v w := by
      rcases hp with h | h
      · right; right; rw [h]
      · rcases h with h | h | h
        · left; exact h
        · right; left; linarith
        · linarith
    have hβ : oriP u v r < 0 ∨ oriP u v w < oriP u v r ∨ oriP u v r = 0 := by
      rcases hr with h | h
      · right; right; rw [h, vu1]
      · rcases h with h | h | h
        · left; exact h
        · right; left; linarith
        · linarith
    have hn : ¬ (oriP u v p = oriP u v w ∧ oriP u v r = 0) := by
      rintro ⟨h1, h2⟩
      apply hnot
      exact ⟨pt_eq_w u v w p hA (by linarith) g3p, pt_eq_u u v w r hA h2 g3r⟩
    have hline := line_case (oriP u v w) (oriP u v p) (oriP u v r) (oriP u v z) s hA g1z (by rw [hz1']; nlinarith) e1 s0 s1 hα hβ hn
    rcases hline with ⟨su, hsu0, hsu1, heq, ha0, hb0⟩ | ⟨sw, hsw0, hsw1, heq, ha0, hb0⟩
    · have hx1 : oriP u v (p + su • (r - p)) = 0 := by rw [oriP_seg]; exact heq
      have hx3 : oriP w u (p + su • (r - p)) = 0 := by rw [oriP_seg, g3p, g3r]; ring
      have hxu := pt_eq_u u v w _ hA hx1 hx3
      have hu : u ∈ segment ℝ p r := by rw [segment_eq_image']; exact ⟨su, ⟨hsu0, hsu1⟩, hxu⟩
      rcases hU hu with h | h
      · apply ha0; rw [h, vu1]
      · apply hb0; rw [h, vu1]
    · have hx1 : oriP u v (p + sw • (r - p)) = oriP u v w := by rw [oriP_seg]; exact heq
      have hx3 : oriP w u (p + sw • (r - p)) = 0 := by rw [oriP_seg, g3p, g3r]; ring
      have hx2 : oriP v w (p + sw • (r - p)) = 0 := by have := ori_sum u v w (p + sw • (r - p)); linarith
      have hxw := pt_eq_w u v w _ hA hx2 hx3
      have hw : w ∈ segment ℝ p r := by rw [segment_eq_image']; exact ⟨sw, ⟨hsw0, hsw1⟩, hxw⟩
      rcases hW hw with h | h
      · apply ha0; rw [h]
      · apply hb0; rw [h]
  · by_cases hr3 : 0 < oriP w u r
    · obtain ⟨t, ht0, ht1, hq1, hq2⟩ := small_t (oriP u v z) (oriP v w z) (oriP u v r) (oriP v w r) g1z g2z
      have hq3 : 0 < oriP w u (z + t • (r - z)) := by rw [oriP_seg, hz3]; nlinarith
      have hmem : z + t • (r - z) ∈ segment ℝ p r := by
        apply (convex_segment p r).segment_subset hz1c (right_mem_segment ℝ p r)
        rw [segment_eq_image']; exact ⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩
      refine hmiss _ hmem ⟨?_, ?_, hq3⟩
      · rw [oriP_seg]; exact hq1
      · rw [oriP_seg]; exact hq2
    · have hp3 : 0 < oriP w u p := by
        have : oriP w u r ≤ 0 := not_lt.mp hr3
        rw [hz3] at e3
        by_contra hcon
        push Not at hcon
        apply hc
        nlinarith
      obtain ⟨t, ht0, ht1, hq1, hq2⟩ := small_t (oriP u v z) (oriP v w z) (oriP u v p) (oriP v w p) g1z g2z
      have hq3 : 0 < oriP w u (z + t • (p - z)) := by rw [oriP_seg, hz3]; nlinarith
      have hmem : z + t • (p - z) ∈ segment ℝ p r := by
        apply (convex_segment p r).segment_subset hz1c (left_mem_segment ℝ p r)
        rw [segment_eq_image']; exact ⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩
      refine hmiss _ hmem ⟨?_, ?_, hq3⟩
      · rw [oriP_seg]; exact hq1
      · rw [oriP_seg]; exact hq2

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.chord_meet
