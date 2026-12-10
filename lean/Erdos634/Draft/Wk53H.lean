import Erdos634.Draft.Wk53G

/-!
# Wk53H: the successor ray and the far edges against the new edges (DCG 19 Lemma 8, atoms: ray `[V, q]` and clearance)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 8.
* `ray_cone`: for `0 < d < pi`, `d < alpha < 2 pi` and `0 <= sin alpha`: `cos alpha sin d - sin alpha cos d < 0` (the outgoing side of the angle `alpha > delta` is outside the cone of the trapezoid;
  this is where `alpha > delta` (the label `p >= 2`) and `alpha < 2 pi` are used).
* `ray_cone_pt`: a point of the ray `[V, q]` (`q = V + lam (cos alpha u + sin alpha vv u)`) with `fy >= 0` is `V` or has `fx sin d - fy cos d < 0`.
* `hd0_geo` (`[Y,V] ∩ [V,q] = {V}`), `hb0_geo`, `hc0_geo` (`[V,q]` misses `[X,Z]`, `[Z,Y]`).
* `norm_fpt_le`, `seg_norm_le`, `disj_of_far`: the new edges lie within `a + 2c` of `V`, so they miss every set at distance `> a + 2c`.
-/

namespace Erdos634.Draft.Wk53

open scoped Classical RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk50 Erdos634.Draft.Wk51

theorem ray_cone {δ α : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < Real.pi) (hα0 : δ < α) (hα1 : α < 2 * Real.pi) (hs : 0 ≤ Real.sin α) :
    Real.cos α * Real.sin δ - Real.sin α * Real.cos δ < 0 := by
  have hpi := Real.pi_pos
  have hle : α ≤ Real.pi := by
    by_contra h
    push_neg at h
    have h1 : 0 < Real.sin (α - Real.pi) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at h1
    linarith
  have h2 : 0 < Real.sin (α - δ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [Real.sin_sub] at h2
  linarith

section
variable {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {δ α lam : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < Real.pi) (hα0 : δ < α) (hα1 : α < 2 * Real.pi) (hl : 0 < lam)
include hu hδ0 hδ1 hα0 hα1 hl

theorem ray_cone_pt {z : Plane} (hz : z ∈ segment ℝ (fpt V u 0 0) (fpt V u (lam * Real.cos α) (lam * Real.sin α))) (hy : 0 ≤ fy V u z) :
    z = fpt V u 0 0 ∨ fx V u z * Real.sin δ - fy V u z * Real.cos δ < 0 := by
  obtain ⟨θ, h0, h1, hx, hy'⟩ := seg_fpt hu V hz
  rcases h0.eq_or_lt with h | h
  · left
    rw [← h] at hx hy'
    exact eq_fpt hu V (by rw [hx]; ring) (by rw [hy']; ring)
  · right
    have hθl : 0 < θ * lam := mul_pos h hl
    have hsin : 0 ≤ Real.sin α := by
      by_contra hneg
      push_neg at hneg
      have : fy V u z < 0 := by rw [hy']; nlinarith
      linarith
    have := ray_cone hδ0 hδ1 hα0 hα1 hsin
    rw [hx, hy']
    have e : ((1 - θ) * 0 + θ * (lam * Real.cos α)) * Real.sin δ - ((1 - θ) * 0 + θ * (lam * Real.sin α)) * Real.cos δ
        = (θ * lam) * (Real.cos α * Real.sin δ - Real.sin α * Real.cos δ) := by ring
    rw [e]
    exact mul_neg_of_pos_of_neg hθl this

variable {a c : ℝ} (hT : TDat a c δ)
include hT

theorem hd0_geo : segment ℝ (fpt V u (c * Real.cos δ) (c * Real.sin δ)) (fpt V u 0 0) ∩
    segment ℝ (fpt V u 0 0) (fpt V u (lam * Real.cos α) (lam * Real.sin α)) = {fpt V u 0 0} := by
  apply Set.Subset.antisymm
  · rintro z ⟨h1, h2⟩
    obtain ⟨θ, g0, g1, hx, hy⟩ := seg_fpt hu V h1
    have hyz : 0 ≤ fy V u z := by
      rw [hy]; nlinarith [mul_pos hT.hc hT.hs]
    rcases ray_cone_pt hu V hδ0 hδ1 hα0 hα1 hl h2 hyz with h | h
    · exact h
    · exfalso
      rw [hx, hy] at h
      nlinarith
  · rintro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

theorem hb0_geo : Disjoint (segment ℝ (fpt V u 0 0) (fpt V u (lam * Real.cos α) (lam * Real.sin α)))
    (segment ℝ (fpt V u a 0) (fpt V u (a - c * Real.cos δ) (c * Real.sin δ))) := by
  have hh : 0 < c * Real.sin δ := mul_pos hT.hc hT.hs
  have ha := hT.ha
  have hc := hT.hc
  have ht := hT.ht
  have hs := hT.hs
  rw [Set.disjoint_left]
  intro z h1 h2
  obtain ⟨θ, g0, g1, hx, hy⟩ := seg_fpt hu V h2
  have hyz : 0 ≤ fy V u z := by rw [hy]; nlinarith
  have hpos : 0 < a - 2 * θ * (c * Real.cos δ) := by
    rcases le_total 0 (Real.cos δ) with hco | hco
    · nlinarith [mul_nonneg hc.le hco, mul_nonneg (mul_nonneg hc.le hco) (sub_nonneg.mpr g1)]
    · nlinarith [mul_nonneg hc.le (neg_nonneg.mpr hco), mul_nonneg (mul_nonneg hc.le (neg_nonneg.mpr hco)) g0]
  rcases ray_cone_pt hu V hδ0 hδ1 hα0 hα1 hl h1 hyz with h | h
  · have h' := congrArg (fx V u) h
    have h'' := congrArg (fy V u) h
    rw [fx_fpt hu] at h'
    rw [fy_fpt hu] at h''
    rw [hy] at h''
    have : θ = 0 := by
      have : θ * (c * Real.sin δ) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact h0
      · exact absurd h0 hh.ne'
    rw [hx, this] at h'
    nlinarith
  · rw [hx, hy] at h
    have e : ((1 - θ) * a + θ * (a - c * Real.cos δ)) * Real.sin δ - ((1 - θ) * 0 + θ * (c * Real.sin δ)) * Real.cos δ
        = Real.sin δ * (a - 2 * θ * (c * Real.cos δ)) := by ring
    rw [e] at h
    nlinarith [mul_pos hs hpos]

theorem hc0_geo : Disjoint (segment ℝ (fpt V u 0 0) (fpt V u (lam * Real.cos α) (lam * Real.sin α)))
    (segment ℝ (fpt V u (a - c * Real.cos δ) (c * Real.sin δ)) (fpt V u (c * Real.cos δ) (c * Real.sin δ))) := by
  have hh : 0 < c * Real.sin δ := mul_pos hT.hc hT.hs
  have ha := hT.ha
  have hc := hT.hc
  have ht := hT.ht
  have hs := hT.hs
  rw [Set.disjoint_left]
  intro z h1 h2
  obtain ⟨θ, g0, g1, hx, hy⟩ := seg_fpt hu V h2
  have hyz : 0 ≤ fy V u z := by rw [hy]; nlinarith
  rcases ray_cone_pt hu V hδ0 hδ1 hα0 hα1 hl h1 hyz with h | h
  · have h'' := congrArg (fy V u) h
    rw [fy_fpt hu, hy] at h''
    nlinarith
  · rw [hx, hy] at h
    have e : ((1 - θ) * (a - c * Real.cos δ) + θ * (c * Real.cos δ)) * Real.sin δ - ((1 - θ) * (c * Real.sin δ) + θ * (c * Real.sin δ)) * Real.cos δ
        = (1 - θ) * Real.sin δ * (a - 2 * c * Real.cos δ) := by ring
    rw [e] at h
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr g1) hs.le) ht.le]

end

/-! ### distance bounds -/

theorem norm_fpt_le {u : Plane} (hu : ‖u‖ = 1) (V : Plane) (x y : ℝ) : ‖fpt V u x y - V‖ ≤ |x| + |y| := by
  have e : fpt V u x y - V = x • u + y • vv u := by unfold fpt; abel
  rw [e]
  calc ‖x • u + y • vv u‖ ≤ ‖x • u‖ + ‖y • vv u‖ := norm_add_le _ _
    _ = |x| + |y| := by rw [norm_smul, norm_smul, hu, norm_vv' hu, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]

theorem seg_norm_le {P Q V z : Plane} {M : ℝ} (hP : ‖P - V‖ ≤ M) (hQ : ‖Q - V‖ ≤ M) (hz : z ∈ segment ℝ P Q) : ‖z - V‖ ≤ M := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  have e : s • P + t • Q - V = s • (P - V) + t • (Q - V) := by
    have : V = (s + t) • V := by rw [hst, one_smul]
    conv_lhs => rw [this]
    module
  rw [e]
  calc ‖s • (P - V) + t • (Q - V)‖ ≤ ‖s • (P - V)‖ + ‖t • (Q - V)‖ := norm_add_le _ _
    _ = s * ‖P - V‖ + t * ‖Q - V‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs, abs_of_nonneg ht]
    _ ≤ s * M + t * M := by gcongr
    _ = M := by rw [← add_mul, hst, one_mul]

theorem disj_of_far {F S : Set Plane} {V : Plane} {ρ M : ℝ} (hF : ∀ z ∈ F, ρ ≤ ‖z - V‖) (hM : M < ρ) (hS : ∀ z ∈ S, ‖z - V‖ ≤ M) :
    Disjoint F S := by
  rw [Set.disjoint_left]
  intro z h1 h2
  have := hF z h1
  have := hS z h2
  linarith

section
variable {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {a c δ : ℝ} (hT : TDat a c δ)
include hu hT

theorem edge_b_norm {z : Plane} (hz : z ∈ segment ℝ (fpt V u a 0) (fpt V u (a - c * Real.cos δ) (c * Real.sin δ))) : ‖z - V‖ ≤ a + 2 * c := by
  have hc := hT.hc
  have ha := hT.ha
  have h1 := Real.abs_cos_le_one δ
  have h2 := Real.abs_sin_le_one δ
  refine seg_norm_le ?_ ?_ hz
  · have := norm_fpt_le hu V a 0
    simp only [abs_zero, add_zero, abs_of_pos ha] at this
    linarith
  · have := norm_fpt_le hu V (a - c * Real.cos δ) (c * Real.sin δ)
    have e1 : |a - c * Real.cos δ| ≤ a + c := by
      rw [abs_le]; constructor <;> nlinarith [abs_le.mp h1, mul_pos hc ha]
    have e2 : |c * Real.sin δ| ≤ c := by
      rw [abs_mul, abs_of_pos hc]; nlinarith
    linarith

theorem edge_c_norm {z : Plane} (hz : z ∈ segment ℝ (fpt V u (a - c * Real.cos δ) (c * Real.sin δ)) (fpt V u (c * Real.cos δ) (c * Real.sin δ))) :
    ‖z - V‖ ≤ a + 2 * c := by
  have hc := hT.hc
  have ha := hT.ha
  have h1 := Real.abs_cos_le_one δ
  have h2 := Real.abs_sin_le_one δ
  refine seg_norm_le ?_ ?_ hz
  · have := norm_fpt_le hu V (a - c * Real.cos δ) (c * Real.sin δ)
    have e1 : |a - c * Real.cos δ| ≤ a + c := by
      rw [abs_le]; constructor <;> nlinarith [abs_le.mp h1, mul_pos hc ha]
    have e2 : |c * Real.sin δ| ≤ c := by
      rw [abs_mul, abs_of_pos hc]; nlinarith
    linarith
  · have := norm_fpt_le hu V (c * Real.cos δ) (c * Real.sin δ)
    have e1 : |c * Real.cos δ| ≤ c := by
      rw [abs_mul, abs_of_pos hc]; nlinarith
    have e2 : |c * Real.sin δ| ≤ c := by
      rw [abs_mul, abs_of_pos hc]; nlinarith
    linarith

theorem edge_d_norm {z : Plane} (hz : z ∈ segment ℝ (fpt V u (c * Real.cos δ) (c * Real.sin δ)) (fpt V u 0 0)) : ‖z - V‖ ≤ a + 2 * c := by
  have hc := hT.hc
  have ha := hT.ha
  have h1 := Real.abs_cos_le_one δ
  have h2 := Real.abs_sin_le_one δ
  refine seg_norm_le ?_ ?_ hz
  · have := norm_fpt_le hu V (c * Real.cos δ) (c * Real.sin δ)
    have e1 : |c * Real.cos δ| ≤ c := by
      rw [abs_mul, abs_of_pos hc]; nlinarith
    have e2 : |c * Real.sin δ| ≤ c := by
      rw [abs_mul, abs_of_pos hc]; nlinarith
    linarith
  · have := norm_fpt_le hu V 0 0
    simp only [abs_zero, add_zero] at this
    linarith

end

end Erdos634.Draft.Wk53
