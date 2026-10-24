-- Draft/LaczFormalDCG19Ear35.lean -- STEP D1 (level version of seg_miss): for the sub-triangle T_l = (l u + (1-l) v, v, l w + (1-l) v), 0 < l < 1 (apex v, same side lines, base on the level g3 = (1-l) A where g3 = oriP w u ·),
--   an edge [p,r] with each endpoint strictly outside the closed triangle T or strictly below the level, and meeting the sides uv, vw only at the permitted vertices (hUV, hVW as in `edge_facts`),
--   misses {x in open T : g3 x > (1-l) A}.  Reduction to `seg_miss_openTri` for T_l.  (Used for the diagonal [v,x], x the deepest vertex of the ear triangle.)
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear18

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4

namespace Erdos634.Draft.LaczFormal4E

/-- apex-side sub-triangle corners -/
noncomputable def subU (l : ℝ) (u v : Plane) : Plane := l • u + (1 - l) • v

theorem sub_ori1 (l : ℝ) (u v w x : Plane) : oriP (subU l u v) v x = l * oriP u v x := by
  unfold oriP subU; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem sub_ori2 (l : ℝ) (u v w x : Plane) : oriP v (subU l w v) x = l * oriP v w x := by
  unfold oriP subU; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem sub_ori3 (l : ℝ) (u v w x : Plane) :
    oriP (subU l w v) (subU l u v) x = l * (oriP w u x - (1 - l) * oriP u v w) := by
  unfold oriP subU; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem sub_oriA (l : ℝ) (u v w : Plane) : oriP (subU l u v) v (subU l w v) = l * l * oriP u v w := by
  unfold oriP subU; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem oriP_comb (a b x y : Plane) (s t : ℝ) (hst : s + t = 1) : oriP a b (s • x + t • y) = s * oriP a b x + t * oriP a b y := by
  unfold oriP; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have : t = 1 - s := by linarith
  subst this; ring

theorem subU_mem (l : ℝ) (h0 : 0 ≤ l) (h1 : l ≤ 1) (u v : Plane) : subU l u v ∈ segment ℝ u v :=
  ⟨l, 1 - l, h0, by linarith, by ring, rfl⟩

theorem subU_ne (l : ℝ) (h1 : l < 1) (u v : Plane) (hA : 0 < oriP u v w) : False ∨ True := Or.inr trivial

theorem edge_miss_level (u v w p r : Plane) (hA : 0 < oriP u v w) (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1)
    (hp : OutTri u v w p ∨ oriP w u p < (1 - l) * oriP u v w) (hr : OutTri u v w r ∨ oriP w u r < (1 - l) * oriP u v w)
    (hUV : ∀ z ∈ segment ℝ p r, z ∈ segment ℝ u v → z = u) (hVW : ∀ z ∈ segment ℝ p r, z ∈ segment ℝ v w → z = w) :
    ∀ q ∈ segment ℝ p r, q ∈ openTri u v w → oriP w u q ≤ (1 - l) * oriP u v w := by
  intro q hq hqT
  by_contra hqlev
  push Not at hqlev
  -- u ∉ [u',v] and w ∉ [v,w']
  have hg3 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → oriP w u (a • subU l u v + b • v) ≥ (1 - l) * oriP u v w := by
    intro a b ha hb hab
    rw [oriP_comb _ _ _ _ _ _ hab]
    have e1 : oriP w u (subU l u v) = (1 - l) * oriP u v w := by
      unfold subU; rw [oriP_comb _ _ _ _ _ _ (by ring)]
      rw [oriP_self_right, oriP_cyc, oriP_cyc]; ring
    have e2 : oriP w u v = oriP u v w := by rw [oriP_cyc, oriP_cyc]
    rw [e1, e2]
    obtain rfl : a = 1 - b := by linarith
    nlinarith [mul_nonneg hb (show 0 ≤ l * oriP u v w from mul_nonneg hl0.le hA.le)]
  have hg3' : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → oriP w u (a • subU l w v + b • v) ≥ (1 - l) * oriP u v w := by
    intro a b ha hb hab
    rw [oriP_comb _ _ _ _ _ _ hab]
    have e1 : oriP w u (subU l w v) = (1 - l) * oriP u v w := by
      unfold subU; rw [oriP_comb _ _ _ _ _ _ (by ring)]
      rw [oriP_self_left, oriP_cyc, oriP_cyc]; ring
    have e2 : oriP w u v = oriP u v w := by rw [oriP_cyc, oriP_cyc]
    rw [e1, e2]
    obtain rfl : a = 1 - b := by linarith
    nlinarith [mul_nonneg hb (show 0 ≤ l * oriP u v w from mul_nonneg hl0.le hA.le)]
  have hA' : 0 < oriP (subU l u v) v (subU l w v) := by rw [sub_oriA]; positivity
  have outT : ∀ x, (OutTri u v w x ∨ oriP w u x < (1 - l) * oriP u v w) → OutTri (subU l u v) v (subU l w v) x := by
    intro x hx
    rcases hx with (h | h | h) | h
    · left; rw [sub_ori1 l u v w x]; nlinarith
    · right; left; rw [sub_ori2 l u v w x]; nlinarith
    · right; right; rw [sub_ori3 l u v w x]; exact mul_neg_of_pos_of_neg hl0 (by nlinarith [mul_pos (sub_pos.2 hl1) hA])
    · right; right; rw [sub_ori3 l u v w x]; exact mul_neg_of_pos_of_neg hl0 (by linarith)
  have hnoU : ∀ z ∈ segment ℝ p r, z ∈ segment ℝ (subU l u v) v → False := by
    intro z hz hz'
    have hzuv : z ∈ segment ℝ u v := (convex_segment u v).segment_subset (subU_mem l hl0.le hl1.le u v) (right_mem_segment ℝ u v) hz'
    have := hUV z hz hzuv
    subst this
    obtain ⟨a, b, ha, hb, hab, hzz⟩ := hz'
    have := hg3 a b ha hb hab
    rw [hzz, oriP_self_right] at this
    nlinarith
  have hnoW : ∀ z ∈ segment ℝ p r, z ∈ segment ℝ v (subU l w v) → False := by
    intro z hz hz'
    have hzvw : z ∈ segment ℝ v w := by
      have hm : subU l w v ∈ segment ℝ w v := subU_mem l hl0.le hl1.le w v
      rw [segment_symm] at hm
      exact (convex_segment v w).segment_subset (left_mem_segment ℝ v w) hm hz'
    have := hVW z hz hzvw
    subst this
    rw [segment_symm] at hz'
    obtain ⟨a, b, ha, hb, hab, hzz⟩ := hz'
    have := hg3' a b ha hb hab
    rw [hzz, oriP_self_left] at this
    nlinarith
  have := seg_miss_openTri (subU l u v) v (subU l w v) p r hA' (Or.inr (outT p hp)) (Or.inr (outT r hr))
    (fun h => (hnoU _ h (left_mem_segment ℝ _ _)).elim) (fun h => (hnoW _ h (right_mem_segment ℝ _ _)).elim)
    (fun z hz hz' => (hnoU z hz hz').elim) (fun z hz hz' => (hnoW z hz hz').elim) q hq
  apply this
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_ori1 l u v w q]; exact mul_pos hl0 hqT.1
  · rw [sub_ori2 l u v w q]; exact mul_pos hl0 hqT.2.1
  · rw [sub_ori3 l u v w q]; exact mul_pos hl0 (by linarith)

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.edge_miss_level
