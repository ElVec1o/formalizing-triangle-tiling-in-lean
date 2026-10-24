-- Draft/LaczFormalDCG19Ear18.lean -- STEP G2 (geometric core, COMPLETE): `seg_miss_openTri`.  An edge [p,r] that meets the sides uv, vw only at the permitted shared vertex,
--   with each endpoint strictly outside the closed ear triangle (u,v,w) or equal to the adjacent triangle vertex (p = w, r = u), misses the open triangle.
--   Forward and backward exit points (`exit_info` twice) give contradictory signs for the uw-orientation.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear17

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4

namespace Erdos634.Draft.LaczFormal4E

theorem seg_miss_openTri (u v w p r : Plane) (hA : 0 < oriP u v w)
    (hp : p = w ∨ OutTri u v w p) (hr : r = u ∨ OutTri u v w r)
    (hU : u ∈ segment ℝ p r → p = u ∨ r = u) (hW : w ∈ segment ℝ p r → p = w ∨ r = w)
    (hUV : ∀ z ∈ segment ℝ p r, z ∈ segment ℝ u v → z = u) (hVW : ∀ z ∈ segment ℝ p r, z ∈ segment ℝ v w → z = w) :
    ∀ q ∈ segment ℝ p r, q ∉ openTri u v w := by
  intro q hq hqT
  rw [segment_eq_image'] at hq
  obtain ⟨s0, ⟨a, b⟩, rfl⟩ := hq
  have hrev : p + s0 • (r - p) = r + (1 - s0) • (p - r) := by
    ext j; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  have hU' : u ∈ segment ℝ r p → r = u ∨ p = u := by rw [segment_symm]; intro h; exact (hU h).symm
  have hW' : w ∈ segment ℝ r p → r = w ∨ p = w := by rw [segment_symm]; intro h; exact (hW h).symm
  have hUV' : ∀ z ∈ segment ℝ r p, z ∈ segment ℝ u v → z = u := by rw [segment_symm]; exact hUV
  have hVW' : ∀ z ∈ segment ℝ r p, z ∈ segment ℝ v w → z = w := by rw [segment_symm]; exact hVW
  have hq3 := hqT.2.2
  rcases hr with hr | hr
  · -- r = u
    rcases hp with hp | hp
    · rw [oriP_seg, hp, hr, oriP_self_right, oriP_self_left] at hq3; simp at hq3
    · have := (exit_info u v w r p hA (1 - s0) (by linarith) (by linarith) (by rw [← hrev]; exact hqT) hp hU' hW' hUV' hVW').1
      rw [hr, oriP_self_right] at this; exact lt_irrefl _ this
  · have h1 := exit_info u v w p r hA s0 a b hqT hr hU hW hUV hVW
    rcases hp with hp | hp
    · have := h1.1; rw [hp, oriP_self_left] at this; exact lt_irrefl _ this
    · have h2 := exit_info u v w r p hA (1 - s0) (by linarith) (by linarith) (by rw [← hrev]; exact hqT) hp hU' hW' hUV' hVW'
      linarith [h1.2, h2.1]

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.seg_miss_openTri
