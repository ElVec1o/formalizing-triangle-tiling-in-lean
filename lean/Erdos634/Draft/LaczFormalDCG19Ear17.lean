-- Draft/LaczFormalDCG19Ear17.lean -- STEP G2c: `seg_miss_openTri`.  An edge [p,r] that meets the sides uv, vw only at the permitted vertices (u resp. w, and only as an endpoint),
--   whose endpoints are outside the closed triangle (or equal to w resp. u), misses the open triangle (u,v,w).  Exit-point lemma + monotonicity of the uw-orientation.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear16

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4

namespace Erdos634.Draft.LaczFormal4E

/-- Strictly outside the closed triangle. -/
def OutTri (u v w x : Plane) : Prop := oriP u v x < 0 ∨ oriP v w x < 0 ∨ oriP w u x < 0

theorem oriP_self_right (a b : Plane) : oriP a b b = 0 := by unfold oriP; ring
theorem oriP_self_left (a b : Plane) : oriP a b a = 0 := by unfold oriP; ring
theorem oriP_cyc (a b c : Plane) : oriP b c a = oriP a b c := by unfold oriP; ring

theorem exit_info (u v w p r : Plane) (hA : 0 < oriP u v w) (s0 : ℝ) (h0 : 0 ≤ s0) (h1 : s0 ≤ 1)
    (hq : p + s0 • (r - p) ∈ openTri u v w) (hr : OutTri u v w r)
    (hU : u ∈ segment ℝ p r → p = u ∨ r = u) (hW : w ∈ segment ℝ p r → p = w ∨ r = w)
    (hUV : ∀ z ∈ segment ℝ p r, z ∈ segment ℝ u v → z = u) (hVW : ∀ z ∈ segment ℝ p r, z ∈ segment ℝ v w → z = w) :
    0 < oriP w u p ∧ oriP w u r ≤ 0 := by
  obtain ⟨s, hs0, hs1, c1, c2, c3, hside⟩ := exit_pt u v w p r s0 h0 h1 hq hr
  have hz : p + s • (r - p) ∈ segment ℝ p r := by
    rw [segment_eq_image']; exact ⟨s, ⟨by linarith, hs1⟩, rfl⟩
  have hu_in : oriP u v u = 0 ∧ oriP v w u = oriP u v w ∧ oriP w u u = 0 := ⟨oriP_self_left _ _, oriP_cyc _ _ _, oriP_self_right _ _⟩
  have hw_in : oriP u v w = oriP u v w ∧ oriP v w w = 0 ∧ oriP w u w = 0 := ⟨rfl, oriP_self_right _ _, oriP_self_left _ _⟩
  rcases hside with ⟨e1, hp1⟩ | ⟨e2, hp2⟩ | ⟨e3, hp3⟩
  · exfalso
    have hzu := hUV _ hz (side_uv u v w _ hA e1 c2 c3)
    rw [hzu] at hz
    rcases hU hz with h | h
    · rw [h, oriP_self_left] at hp1; exact lt_irrefl _ hp1
    · rw [h] at hr
      rcases hr with h | h | h <;> linarith [hu_in.1, hu_in.2.1, hu_in.2.2]
  · exfalso
    have hzw := hVW _ hz (side_vw u v w _ hA c1 e2 c3)
    rw [hzw] at hz
    rcases hW hz with h | h
    · rw [h, oriP_self_right] at hp2; exact lt_irrefl _ hp2
    · rw [h] at hr
      rcases hr with h | h | h <;> linarith [hw_in.1, hw_in.2.1, hw_in.2.2]
  · refine ⟨hp3, ?_⟩
    rw [oriP_seg] at e3
    nlinarith

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.exit_info
