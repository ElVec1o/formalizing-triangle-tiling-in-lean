import Erdos634.Draft.Wk63B

/-!
# Wk63C: coordinate-level segment lemmas in a frame (separation by an affine functional, adjacency at a common vertex) (atom T3-2c, part 2)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case II (the simplicity of the polygon `D`).
For points `fpt O u x y` of a frame and an affine functional `lin a b c0 x y = a x + b y + c0`:
* `sep_disj`: `lin <= 0` at both ends of one segment and `> 0` at both ends of the other: the segments are disjoint;
* `adj_via`: `lin q = 0` and `lin p * lin r < 0`: `[p,q] meet [q,r] = {q}`;
* `adj_line_l`, `adj_line_r`: `lin` vanishes on one of the two segments and not at the far end of the other.
-/

namespace Erdos634.Draft.Wk63

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53

noncomputable def lin (a b c0 x y : ℝ) : ℝ := a * x + b * y + c0

theorem lin_comb (a b c0 x1 y1 x2 y2 θ : ℝ) :
    lin a b c0 ((1 - θ) * x1 + θ * x2) ((1 - θ) * y1 + θ * y2) = (1 - θ) * lin a b c0 x1 y1 + θ * lin a b c0 x2 y2 := by
  unfold lin; ring

section
variable {u : Plane} (hu : ‖u‖ = 1) (O : Plane) {a b c0 : ℝ}
include hu

theorem sep_disj {x1 y1 x2 y2 x3 y3 x4 y4 : ℝ}
    (h1 : lin a b c0 x1 y1 ≤ 0) (h2 : lin a b c0 x2 y2 ≤ 0) (h3 : 0 < lin a b c0 x3 y3) (h4 : 0 < lin a b c0 x4 y4) :
    Disjoint (segment ℝ (fpt O u x1 y1) (fpt O u x2 y2)) (segment ℝ (fpt O u x3 y3) (fpt O u x4 y4)) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  obtain ⟨θ, t0, t1, hx, hy⟩ := seg_fpt hu O hz
  obtain ⟨θ', s0, s1, hx', hy'⟩ := seg_fpt hu O hz'
  have e1 : lin a b c0 (fx O u z) (fy O u z) = (1 - θ) * lin a b c0 x1 y1 + θ * lin a b c0 x2 y2 := by
    rw [hx, hy]; exact lin_comb ..
  have e2 : lin a b c0 (fx O u z) (fy O u z) = (1 - θ') * lin a b c0 x3 y3 + θ' * lin a b c0 x4 y4 := by
    rw [hx', hy']; exact lin_comb ..
  have l1 : (1 - θ) * lin a b c0 x1 y1 + θ * lin a b c0 x2 y2 ≤ 0 := by nlinarith [mul_nonneg (sub_nonneg.2 t1) (neg_nonneg.2 h1), mul_nonneg t0 (neg_nonneg.2 h2)]
  have l2 : 0 < (1 - θ') * lin a b c0 x3 y3 + θ' * lin a b c0 x4 y4 := by
    rcases eq_or_lt_of_le s0 with h | h
    · rw [← h]; simpa using h3
    · nlinarith [mul_nonneg (sub_nonneg.2 s1) h3.le, mul_pos h h4]
  linarith

theorem adj_via {xp yp xq yq xr yr : ℝ} (hq : lin a b c0 xq yq = 0) (hpr : lin a b c0 xp yp * lin a b c0 xr yr < 0) :
    segment ℝ (fpt O u xp yp) (fpt O u xq yq) ∩ segment ℝ (fpt O u xq yq) (fpt O u xr yr) = {fpt O u xq yq} := by
  ext z
  constructor
  · rintro ⟨hz, hz'⟩
    obtain ⟨θ, t0, t1, hx, hy⟩ := seg_fpt hu O hz
    obtain ⟨θ', s0, s1, hx', hy'⟩ := seg_fpt hu O hz'
    have e1 : lin a b c0 (fx O u z) (fy O u z) = (1 - θ) * lin a b c0 xp yp := by
      rw [hx, hy, lin_comb, hq]; ring
    have e2 : lin a b c0 (fx O u z) (fy O u z) = θ' * lin a b c0 xr yr := by
      rw [hx', hy', lin_comb, hq]; ring
    have hθ : θ = 1 := by
      rcases lt_or_gt_of_ne (show lin a b c0 xp yp ≠ 0 by intro h; rw [h] at hpr; simp at hpr) with hp | hp
      · have hr : 0 < lin a b c0 xr yr := by nlinarith
        have : (1 - θ) * lin a b c0 xp yp = 0 := by nlinarith [mul_nonneg (sub_nonneg.2 t1) (neg_nonneg.2 hp.le), mul_nonneg s0 hr.le]
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · linarith
      · have hr : lin a b c0 xr yr < 0 := by nlinarith
        have : (1 - θ) * lin a b c0 xp yp = 0 := by nlinarith [mul_nonneg (sub_nonneg.2 t1) hp.le, mul_nonneg s0 (neg_nonneg.2 hr.le)]
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · linarith
    subst hθ
    rw [Set.mem_singleton_iff]
    refine eq_fpt hu O ?_ ?_
    · rw [hx]; ring
    · rw [hy]; ring
  · rintro rfl
    exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

/-- `lin` vanishes at `p` and `q` (so on the segment `[p, q]`) and not at `r` -/
theorem adj_line_l {xp yp xq yq xr yr : ℝ} (hp : lin a b c0 xp yp = 0) (hq : lin a b c0 xq yq = 0) (hr : lin a b c0 xr yr ≠ 0) :
    segment ℝ (fpt O u xp yp) (fpt O u xq yq) ∩ segment ℝ (fpt O u xq yq) (fpt O u xr yr) = {fpt O u xq yq} := by
  ext z
  constructor
  · rintro ⟨hz, hz'⟩
    obtain ⟨θ, t0, t1, hx, hy⟩ := seg_fpt hu O hz
    obtain ⟨θ', s0, s1, hx', hy'⟩ := seg_fpt hu O hz'
    have e1 : lin a b c0 (fx O u z) (fy O u z) = 0 := by rw [hx, hy, lin_comb, hp, hq]; ring
    have e2 : lin a b c0 (fx O u z) (fy O u z) = θ' * lin a b c0 xr yr := by rw [hx', hy', lin_comb, hq]; ring
    have : θ' = 0 := by
      rcases mul_eq_zero.1 (e2.symm.trans e1) with h | h
      · exact h
      · exact absurd h hr
    subst this
    rw [Set.mem_singleton_iff]
    refine eq_fpt hu O ?_ ?_
    · rw [hx']; ring
    · rw [hy']; ring
  · rintro rfl
    exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

theorem adj_line_r {xp yp xq yq xr yr : ℝ} (hp : lin a b c0 xp yp ≠ 0) (hq : lin a b c0 xq yq = 0) (hr : lin a b c0 xr yr = 0) :
    segment ℝ (fpt O u xp yp) (fpt O u xq yq) ∩ segment ℝ (fpt O u xq yq) (fpt O u xr yr) = {fpt O u xq yq} := by
  rw [Set.inter_comm, segment_symm ℝ (fpt O u xp yp), segment_symm ℝ (fpt O u xq yq) (fpt O u xr yr)]
  exact adj_line_l hu O hr hq hp

end

end Erdos634.Draft.Wk63
