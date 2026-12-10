import Erdos634.Draft.Wk53F
import Erdos634.Draft.Wk53D

/-!
# Wk53G: frame geometry of the new edges `[Pr,X]`, `[X,Z]`, `[Z,Y]`, `[Y,V]` (DCG 19 Lemma 8, atom: pairs among the new edges)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 8.
Frame `(u, vv u)` at `V`; `Pr = (D, 0)` the predecessor, `X = (a, 0)`, `Z = (a - c cos d, c sin d)`, `Y = (c cos d, c sin d)`, `V = (0, 0)`; `TDat a c d`, `a < D`.
Each statement is one of the hypotheses of `Wk53F.simpleLoop_ext` that does not involve the old edges:
`seg_fpt` (a point of a frame segment has the convex combination of the coordinates), `eq_fpt`, and
`hXs_geo` (`[Pr,X] ⊆ [Pr,V]`), `hXv_geo` (`V ∉ [Pr,X]`), `hab_geo`, `hbc_geo`, `hcd_geo` (adjacent new edges meet in the common vertex only),
`hac_geo`, `had_geo`, `hbd_geo` (non-adjacent new edges are disjoint).
-/

namespace Erdos634.Draft.Wk53

open scoped Classical RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk50 Erdos634.Draft.Wk51

theorem seg_fpt {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {x1 y1 x2 y2 : ℝ} {z : Plane}
    (hz : z ∈ segment ℝ (fpt V u x1 y1) (fpt V u x2 y2)) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ fx V u z = (1 - θ) * x1 + θ * x2 ∧ fy V u z = (1 - θ) * y1 + θ * y2 := by
  obtain ⟨θ, h0, h1, hx, hy⟩ := frame_seg hu V hz
  exact ⟨θ, h0, h1, by rw [hx, fx_fpt hu, fx_fpt hu], by rw [hy, fy_fpt hu, fy_fpt hu]⟩

theorem eq_fpt {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {z : Plane} {x y : ℝ} (hx : fx V u z = x) (hy : fy V u z = y) :
    z = fpt V u x y := by
  rw [← hx, ← hy]; exact (fpt_fco hu V z).symm

theorem fpt_mem_seg {u : Plane} (V : Plane) (x1 y1 x2 y2 θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    fpt V u ((1 - θ) * x1 + θ * x2) ((1 - θ) * y1 + θ * y2) ∈ segment ℝ (fpt V u x1 y1) (fpt V u x2 y2) :=
  ⟨1 - θ, θ, by linarith, h0, by ring, by unfold fpt; module⟩

section
variable {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {a c δ D : ℝ} (hT : TDat a c δ) (haD : a < D)
include hu hT haD

theorem hXs_geo : segment ℝ (fpt V u D 0) (fpt V u a 0) ⊆ segment ℝ (fpt V u D 0) (fpt V u 0 0) := by
  have hD : 0 < D := lt_trans hT.ha haD
  have hX : fpt V u a 0 ∈ segment ℝ (fpt V u D 0) (fpt V u 0 0) := by
    have := fpt_mem_seg (u := u) V D 0 0 0 ((D - a) / D) (by apply div_nonneg <;> linarith) (by rw [div_le_one hD]; linarith [hT.ha])
    convert this using 2 <;> field_simp <;> ring
  exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hX

theorem hXv_geo : fpt V u 0 0 ∉ segment ℝ (fpt V u D 0) (fpt V u a 0) := by
  intro h
  obtain ⟨θ, h0, h1, hx, _⟩ := seg_fpt hu V h
  rw [fx_fpt hu] at hx
  nlinarith [hT.ha]

theorem hab_geo : segment ℝ (fpt V u D 0) (fpt V u a 0) ∩ segment ℝ (fpt V u a 0) (fpt V u (a - c * Real.cos δ) (c * Real.sin δ)) = {fpt V u a 0} := by
  have hh : 0 < c * Real.sin δ := mul_pos hT.hc hT.hs
  apply Set.Subset.antisymm
  · rintro z ⟨h1, h2⟩
    obtain ⟨θ1, _, _, hx1, hy1⟩ := seg_fpt hu V h1
    obtain ⟨θ2, g0, g1, hx2, hy2⟩ := seg_fpt hu V h2
    have hθ : θ2 = 0 := by
      have : θ2 * (c * Real.sin δ) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hh.ne'
    rw [hθ] at hx2 hy2
    exact eq_fpt hu V (by rw [hx2]; ring) (by rw [hy2]; ring)
  · rintro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

theorem hbc_geo : segment ℝ (fpt V u a 0) (fpt V u (a - c * Real.cos δ) (c * Real.sin δ)) ∩
    segment ℝ (fpt V u (a - c * Real.cos δ) (c * Real.sin δ)) (fpt V u (c * Real.cos δ) (c * Real.sin δ)) =
    {fpt V u (a - c * Real.cos δ) (c * Real.sin δ)} := by
  have hh : 0 < c * Real.sin δ := mul_pos hT.hc hT.hs
  apply Set.Subset.antisymm
  · rintro z ⟨h1, h2⟩
    obtain ⟨θ1, g0, g1, hx1, hy1⟩ := seg_fpt hu V h1
    obtain ⟨θ2, _, _, hx2, hy2⟩ := seg_fpt hu V h2
    have hθ : θ1 = 1 := by
      have : (1 - θ1) * (c * Real.sin δ) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hh.ne'
    rw [hθ] at hx1 hy1
    exact eq_fpt hu V (by rw [hx1]; ring) (by rw [hy1]; ring)
  · rintro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

theorem hcd_geo : segment ℝ (fpt V u (a - c * Real.cos δ) (c * Real.sin δ)) (fpt V u (c * Real.cos δ) (c * Real.sin δ)) ∩
    segment ℝ (fpt V u (c * Real.cos δ) (c * Real.sin δ)) (fpt V u 0 0) = {fpt V u (c * Real.cos δ) (c * Real.sin δ)} := by
  have hh : 0 < c * Real.sin δ := mul_pos hT.hc hT.hs
  apply Set.Subset.antisymm
  · rintro z ⟨h1, h2⟩
    obtain ⟨θ1, _, _, hx1, hy1⟩ := seg_fpt hu V h1
    obtain ⟨θ2, g0, g1, hx2, hy2⟩ := seg_fpt hu V h2
    have hθ : θ2 = 0 := by
      have : θ2 * (c * Real.sin δ) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hh.ne'
    rw [hθ] at hx2 hy2
    exact eq_fpt hu V (by rw [hx2]; ring) (by rw [hy2]; ring)
  · rintro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

theorem hac_geo : Disjoint (segment ℝ (fpt V u D 0) (fpt V u a 0))
    (segment ℝ (fpt V u (a - c * Real.cos δ) (c * Real.sin δ)) (fpt V u (c * Real.cos δ) (c * Real.sin δ))) := by
  have hh : 0 < c * Real.sin δ := mul_pos hT.hc hT.hs
  rw [Set.disjoint_left]
  intro z h1 h2
  obtain ⟨θ1, _, _, _, hy1⟩ := seg_fpt hu V h1
  obtain ⟨θ2, _, _, _, hy2⟩ := seg_fpt hu V h2
  nlinarith

theorem had_geo : Disjoint (segment ℝ (fpt V u D 0) (fpt V u a 0)) (segment ℝ (fpt V u (c * Real.cos δ) (c * Real.sin δ)) (fpt V u 0 0)) := by
  have hh : 0 < c * Real.sin δ := mul_pos hT.hc hT.hs
  rw [Set.disjoint_left]
  intro z h1 h2
  obtain ⟨θ1, g0, g1, hx1, hy1⟩ := seg_fpt hu V h1
  obtain ⟨θ2, k0, k1, hx2, hy2⟩ := seg_fpt hu V h2
  have hθ : θ2 = 1 := by
    have : (1 - θ2) * (c * Real.sin δ) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hh.ne'
  rw [hθ] at hx2
  nlinarith [hT.ha]

theorem hbd_geo : Disjoint (segment ℝ (fpt V u a 0) (fpt V u (a - c * Real.cos δ) (c * Real.sin δ)))
    (segment ℝ (fpt V u (c * Real.cos δ) (c * Real.sin δ)) (fpt V u 0 0)) := by
  have hh : 0 < c * Real.sin δ := mul_pos hT.hc hT.hs
  have ht := hT.ht
  have hc := hT.hc
  have ha := hT.ha
  rw [Set.disjoint_left]
  intro z h1 h2
  obtain ⟨θ1, g0, g1, hx1, hy1⟩ := seg_fpt hu V h1
  obtain ⟨θ2, k0, k1, hx2, hy2⟩ := seg_fpt hu V h2
  have hθ : θ1 = 1 - θ2 := by
    have : (θ1 - (1 - θ2)) * (c * Real.sin δ) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hh.ne'
  have hx : (1 - θ1) * a + θ1 * (a - c * Real.cos δ) = (1 - θ2) * (c * Real.cos δ) + θ2 * 0 := by rw [← hx1, ← hx2]
  rw [hθ] at hx
  rcases le_total 0 (Real.cos δ) with hco | hco
  · have : c * Real.cos δ ≥ 0 := mul_nonneg hc.le hco
    nlinarith [mul_nonneg this k0, mul_nonneg this (sub_nonneg.mpr k1)]
  · have : c * Real.cos δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le hco
    nlinarith [mul_nonneg (neg_nonneg.mpr this) k0, mul_nonneg (neg_nonneg.mpr this) (sub_nonneg.mpr k1)]

end

end Erdos634.Draft.Wk53
