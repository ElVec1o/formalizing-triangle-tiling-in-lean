-- Draft/LaczFormalDCG19Ear11.lean -- STEP B4a of `thm4_simple_polygon` (empty-ear case, parity side): if v is weakly left of the boundary of Q, v ∉ ∂Q, and the open ear triangle (u,v,w)
--   (positively oriented) contains no boundary point of Q, then the parity of Q is 0 on the whole open triangle (`par_zero_openTri`): near v by Ear10, then spread by Ear8.
--   This is exactly the hypothesis `hempty` of `ear_region` (Ear4), for Q = the polygon with the ear vertex removed.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear10
import Erdos634.Draft.LaczFormalDCG19Ear4

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4

namespace Erdos634.Draft.LaczFormal4E

theorem oriP_seg (a b x z : Plane) (t : ℝ) : oriP a b (x + t • (z - x)) = (1 - t) * oriP a b x + t * oriP a b z := by
  simp only [oriP, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring

theorem comb_pos (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) (t0 : 0 ≤ t) (t1 : t ≤ 1) : 0 < (1 - t) * a + t * b := by
  rcases eq_or_lt_of_le t0 with h | h
  · subst h; simpa using ha
  · nlinarith [mul_pos h hb, mul_nonneg (sub_nonneg.mpr t1) ha.le]

theorem openTri_seg (u v w x z : Plane) (hx : x ∈ openTri u v w) (hz : z ∈ openTri u v w) (t : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    x + t • (z - x) ∈ openTri u v w := by
  obtain ⟨a1, a2, a3⟩ := hx
  obtain ⟨b1, b2, b3⟩ := hz
  refine ⟨?_, ?_, ?_⟩ <;> rw [oriP_seg] <;> apply comb_pos <;> assumption

theorem openTri_near (u v w : Plane) (hA : 0 < oriP u v w) (δ : ℝ) (hδ : 0 < δ) : ∃ z ∈ openTri u v w, dist z v < δ := by
  set m : Plane := u + (1 / 2 : ℝ) • (w - u) with hm
  set N : ℝ := ‖m - v‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  set ε : ℝ := min (1 / 2) (δ / (2 * (N + 1))) with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hε1 : ε ≤ 1 / 2 := min_le_left _ _
  have hε2 : ε ≤ δ / (2 * (N + 1)) := min_le_right _ _
  refine ⟨v + ε • (m - v), ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [oriP_seg, hm, show u + (1 / 2 : ℝ) • (w - u) = u + (1/2 : ℝ) • (w - u) from rfl, oriP_seg]
    have e1 : oriP u v v = 0 := by unfold oriP; ring
    have e2 : oriP u v u = 0 := by unfold oriP; ring
    rw [e1, e2]; nlinarith
  · rw [oriP_seg, hm, oriP_seg]
    have e1 : oriP v w v = 0 := by unfold oriP; ring
    have e2 : oriP v w w = 0 := by unfold oriP; ring
    have e3 : oriP v w u = oriP u v w := by unfold oriP; ring
    rw [e1, e2, e3]; nlinarith
  · rw [oriP_seg, hm, oriP_seg]
    have e1 : oriP w u u = 0 := by unfold oriP; ring
    have e2 : oriP w u w = 0 := by unfold oriP; ring
    have e3 : oriP w u v = oriP u v w := by unfold oriP; ring
    rw [e1, e2, e3]; nlinarith
  · have : v + ε • (m - v) - v = ε • (m - v) := by abel
    rw [dist_eq_norm, this, norm_smul, Real.norm_of_nonneg hε0.le, ← hN]
    have h1 : ε * N ≤ δ / (2 * (N + 1)) * N := by nlinarith
    have h2 : δ / (2 * (N + 1)) * N < δ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    linarith

theorem par_zero_openTri {n : ℕ} [NeZero n] (Q : SimplePoly n) (u v w : Plane) (hA : 0 < oriP u v w)
    (hv : v ∉ Q.boundary) (hl : ∀ q ∈ Q.boundary, v 0 ≤ q 0) (hdis : ∀ q ∈ Q.boundary, q ∉ openTri u v w) :
    ∀ x ∈ openTri u v w, Q.par x = 0 := by
  obtain ⟨δ, hδ, hz⟩ := par_zero_near Q v hv hl
  obtain ⟨z, hzT, hzd⟩ := openTri_near u v w hA δ hδ
  intro x hx
  have : Q.par x = Q.par z := by
    apply par_const_seg
    intro q hq hqB
    rw [segment_eq_image'] at hq
    obtain ⟨t, ⟨t0, t1⟩, rfl⟩ := hq
    exact hdis _ hqB (openTri_seg u v w x z hx hzT t t0 t1)
  rw [this]; exact hz z hzd

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.par_zero_openTri
