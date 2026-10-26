import Mathlib
import Erdos634.VertexSector
import Erdos634.Draft.BRPFW4Bridge6

/-!
Credit: Michael Beeson and Rosu (Lemma 34: the tile with its `beta` angle fills the leftover sector), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4 S6: polar angle of a vector in the upper half plane  (NOTE/UNAUDITED)
`pol x = arccos (x_0 / ‖x‖)`.  For `x ≠ 0`, `0 ≤ x_1`: `x = ‖x‖ (cos (pol x), sin (pol x))`, `cross x y = ‖x‖ ‖y‖ sin (pol y - pol x)`; the angle between `x` and `y` is `|pol x - pol y|`.
`sector_core`: the arithmetic of "a cone of width `beta` disjoint from `(0,alpha)` and `(pi-gamma,pi)` is `(alpha, pi-gamma)`".
-/

open scoped Classical

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord

noncomputable def pol (x : Plane) : ℝ := Real.arccos (x 0 / ‖x‖)

theorem pol_mem {x : Plane} : 0 ≤ pol x ∧ pol x ≤ Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

theorem norm_pos_of_ne {x : Plane} (hx : x ≠ 0) : 0 < ‖x‖ := norm_pos_iff.mpr hx

theorem pol_cos {x : Plane} (hx : x ≠ 0) : Real.cos (pol x) = x 0 / ‖x‖ := by
  have hn := norm_pos_of_ne hx
  have h2 := Erdos634.Geometry.norm_sq_coords x
  unfold pol
  apply Real.cos_arccos
  · rw [le_div_iff₀ hn]; nlinarith [sq_nonneg (x 1), sq_nonneg (x 0 + ‖x‖)]
  · rw [div_le_one hn]; nlinarith [sq_nonneg (x 1), sq_nonneg (x 0 - ‖x‖)]

theorem pol_sin {x : Plane} (hx : x ≠ 0) (hy : 0 ≤ x 1) : Real.sin (pol x) = x 1 / ‖x‖ := by
  have hn := norm_pos_of_ne hx
  have h2 := Erdos634.Geometry.norm_sq_coords x
  unfold pol
  rw [Real.sin_arccos]
  have : 1 - (x 0 / ‖x‖) ^ 2 = (x 1 / ‖x‖) ^ 2 := by
    field_simp; nlinarith [h2]
  rw [this, Real.sqrt_sq (div_nonneg hy hn.le)]

theorem pol_cross {x y : Plane} (hx : x ≠ 0) (hy : y ≠ 0) (hx1 : 0 ≤ x 1) (hy1 : 0 ≤ y 1) :
    cross x y = ‖x‖ * ‖y‖ * Real.sin (pol y - pol x) := by
  have hnx := norm_pos_of_ne hx
  have hny := norm_pos_of_ne hy
  rw [Real.sin_sub, pol_sin hy hy1, pol_cos hx, pol_cos hy, pol_sin hx hx1]
  unfold cross
  field_simp

theorem pol_inner {x y : Plane} (hx : x ≠ 0) (hy : y ≠ 0) (hx1 : 0 ≤ x 1) (hy1 : 0 ≤ y 1) :
    x 0 * y 0 + x 1 * y 1 = ‖x‖ * ‖y‖ * Real.cos (pol x - pol y) := by
  have hnx := norm_pos_of_ne hx
  have hny := norm_pos_of_ne hy
  rw [Real.cos_sub, pol_sin hy hy1, pol_cos hx, pol_cos hy, pol_sin hx hx1]
  field_simp

/-- the unordered angle between two upper-half-plane vectors is the difference of their polar angles -/
theorem pol_angle {x y : Plane} (hx : x ≠ 0) (hy : y ≠ 0) (hx1 : 0 ≤ x 1) (hy1 : 0 ≤ y 1) :
    InnerProductGeometry.angle x y = |pol x - pol y| := by
  have hnx := norm_pos_of_ne hx
  have hny := norm_pos_of_ne hy
  have hin : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
    rw [Erdos634.Geometry.inner_coords]
  unfold InnerProductGeometry.angle
  rw [hin, pol_inner hx hy hx1 hy1]
  have hne : ‖x‖ * ‖y‖ ≠ 0 := (mul_pos hnx hny).ne'
  rw [mul_div_cancel_left₀ _ hne]
  obtain ⟨a0, a1⟩ := pol_mem (x := x)
  obtain ⟨b0, b1⟩ := pol_mem (x := y)
  rcases le_total (pol x) (pol y) with h | h
  · rw [abs_of_nonpos (by linarith), ← Real.cos_neg, neg_sub]
    exact Real.arccos_cos (by linarith) (by linarith)
  · rw [abs_of_nonneg (by linarith)]
    exact Real.arccos_cos (by linarith) (by linarith)

/-- **The arithmetic of the leftover sector**: a cone `(a, b)` of width `beta = pi - alpha - gamma` inside `[0, pi]`
that meets neither `(0, alpha)` nor `(pi - gamma, pi)` is exactly `(alpha, pi - gamma)`. -/
theorem sector_core {a b α γ : ℝ} (ha : 0 ≤ a) (hb : b ≤ Real.pi) (hab : a < b) (hα : 0 < α) (hγ : 0 < γ)
    (hw : b - a = Real.pi - α - γ)
    (H1 : ¬ ∃ φ : ℝ, 0 < φ ∧ φ < α ∧ a < φ ∧ φ < b)
    (H2 : ¬ ∃ φ : ℝ, Real.pi - γ < φ ∧ φ < Real.pi ∧ a < φ ∧ φ < b) :
    a = α ∧ b = Real.pi - γ := by
  have h1 : α ≤ a := by
    by_contra h
    push_neg at h
    exact H1 ⟨(a + min b α) / 2, by have := lt_min hab h; linarith, by have := min_le_right b α; linarith,
      by have := lt_min hab h; linarith, by have := min_le_left b α; have := lt_min hab h; linarith⟩
  have h2 : b ≤ Real.pi - γ := by
    by_contra h
    push_neg at h
    exact H2 ⟨(max a (Real.pi - γ) + b) / 2, by have := le_max_right a (Real.pi - γ); linarith, by
      have := max_lt (show a < Real.pi by linarith) (show Real.pi - γ < Real.pi by linarith); linarith,
      by have := le_max_left a (Real.pi - γ); linarith,
      by have := max_lt hab h; linarith⟩
  constructor <;> linarith

end Erdos634.Draft.BRPFW4
