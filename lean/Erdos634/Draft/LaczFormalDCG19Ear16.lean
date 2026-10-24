-- Draft/LaczFormalDCG19Ear16.lean -- STEP G2b: Plane form of the exit point (`exit_pt`) and barycentric side membership (`side_uv`, `side_vw`, `side_wu`): a point of the closed triangle with one orientation 0 lies on that side segment.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear15

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4

namespace Erdos634.Draft.LaczFormal4E

theorem exit_pt (u v w p r : Plane) (s0 : ℝ) (h0 : 0 ≤ s0) (h1 : s0 ≤ 1) (hq : p + s0 • (r - p) ∈ openTri u v w)
    (hr : oriP u v r < 0 ∨ oriP v w r < 0 ∨ oriP w u r < 0) :
    ∃ s : ℝ, s0 < s ∧ s ≤ 1 ∧ 0 ≤ oriP u v (p + s • (r - p)) ∧ 0 ≤ oriP v w (p + s • (r - p)) ∧ 0 ≤ oriP w u (p + s • (r - p)) ∧
      ((oriP u v (p + s • (r - p)) = 0 ∧ 0 < oriP u v p) ∨ (oriP v w (p + s • (r - p)) = 0 ∧ 0 < oriP v w p) ∨
        (oriP w u (p + s • (r - p)) = 0 ∧ 0 < oriP w u p)) := by
  obtain ⟨q1, q2, q3⟩ := hq
  rw [oriP_seg] at q1 q2 q3
  obtain ⟨s, k, hs0, hs1, hz, hP, hall⟩ := min_root ![oriP u v p, oriP v w p, oriP w u p] ![oriP u v r, oriP v w r, oriP w u r] s0 h0 h1
    (by intro k; fin_cases k <;> simpa using ‹_›) (by rcases hr with h | h | h; exacts [⟨0, by simpa using h⟩, ⟨1, by simpa using h⟩, ⟨2, by simpa using h⟩])
  refine ⟨s, hs0, hs1, ?_, ?_, ?_, ?_⟩
  · have := hall 0; rw [oriP_seg]; simpa using this
  · have := hall 1; rw [oriP_seg]; simpa using this
  · have := hall 2; rw [oriP_seg]; simpa using this
  · fin_cases k
    · left; rw [oriP_seg]; exact ⟨by simpa using hz, by simpa using hP⟩
    · right; left; rw [oriP_seg]; exact ⟨by simpa using hz, by simpa using hP⟩
    · right; right; rw [oriP_seg]; exact ⟨by simpa using hz, by simpa using hP⟩

theorem ori_sum (u v w z : Plane) : oriP u v z + oriP v w z + oriP w u z = oriP u v w := by
  unfold oriP; ring

theorem side_uv (u v w z : Plane) (hA : 0 < oriP u v w) (h1 : oriP u v z = 0) (h2 : 0 ≤ oriP v w z) (h3 : 0 ≤ oriP w u z) :
    z ∈ segment ℝ u v := by
  have hs := ori_sum u v w z
  refine ⟨oriP v w z / oriP u v w, oriP w u z / oriP u v w, div_nonneg h2 hA.le, div_nonneg h3 hA.le, ?_, ?_⟩
  · rw [← add_div, div_eq_one_iff_eq hA.ne']; linarith
  · ext j; fin_cases j
    · have e : oriP u v w * z 0 = oriP v w z * u 0 + oriP w u z * v 0 + oriP u v z * w 0 := by unfold oriP; ring
      rw [h1] at e
      simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp; linarith
    · have e : oriP u v w * z 1 = oriP v w z * u 1 + oriP w u z * v 1 + oriP u v z * w 1 := by unfold oriP; ring
      rw [h1] at e
      simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp; linarith

theorem side_vw (u v w z : Plane) (hA : 0 < oriP u v w) (h1 : 0 ≤ oriP u v z) (h2 : oriP v w z = 0) (h3 : 0 ≤ oriP w u z) :
    z ∈ segment ℝ v w := by
  have hA' : 0 < oriP v w u := by unfold oriP at *; nlinarith
  have := side_uv v w u z hA' h2 (by have : oriP w u z = oriP w u z := rfl; exact h3) (by exact h1)
  exact this

theorem side_wu (u v w z : Plane) (hA : 0 < oriP u v w) (h1 : 0 ≤ oriP u v z) (h2 : 0 ≤ oriP v w z) (h3 : oriP w u z = 0) :
    z ∈ segment ℝ w u := by
  have hA' : 0 < oriP w u v := by unfold oriP at *; nlinarith
  exact side_uv w u v z hA' h3 h1 h2

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.exit_pt
#print axioms Erdos634.Draft.LaczFormal4E.side_uv
