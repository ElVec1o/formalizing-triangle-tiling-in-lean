import Erdos634.Draft.Wk51R
import Erdos634.Draft.Wk53A

/-!
# Wk53B: the angle layer for the vertex deletion of DCG 19 Lemma 8 (frame form of a corner and its inverse)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 8.
Frame `(u, vv u)` (clockwise orthonormal) at a vertex `V`, with `u` the unit vector from `V` towards its predecessor.
* `corner_frame_u`: if `p = V + s (x1 u + y1 vv u)`, `q = V + t (x2 u + y2 vv u)` (unit coordinates, `s, t > 0`), then the interior angle `intAngle3 p V q` is the `alpha in (0, 2 pi)`
  with `cos alpha = x1 x2 + y1 y2`, `sin alpha = x1 y2 - y1 x2` (the rotation form: the outgoing direction is the incoming one turned clockwise by `alpha`).
  This is `Wk50.corner_frame` in the frame `(-u, vv (-u))`.
* `succ_frame`: the converse: `p - V = d u` and the interior angle `alpha` at `V` give `q = V + |q - V| (cos alpha u + sin alpha vv u)`.
* `intAngle3_lt_two_pi`: the interior angle of a non-degenerate corner is `< 2 pi` (a spike is not an angle of a simple polygon).
-/

namespace Erdos634.Draft.Wk53

open scoped Classical RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk50 Erdos634.Draft.Wk51

theorem vv_neg (u : Plane) : vv (-u) = -vv u := by
  ext i; fin_cases i <;> simp [vv]

theorem corner_frame_u {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {s t x1 y1 x2 y2 α : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h1 : x1 ^ 2 + y1 ^ 2 = 1) (h2 : x2 ^ 2 + y2 ^ 2 = 1) (hα0 : 0 < α) (hα1 : α < 2 * Real.pi)
    (hc : Real.cos α = x1 * x2 + y1 * y2) (hsn : Real.sin α = x1 * y2 - y1 * x2) :
    intAngle3 (V + s • (x1 • u + y1 • vv u)) V (V + t • (x2 • u + y2 • vv u)) = α := by
  have hu' : ‖-u‖ = 1 := by rw [norm_neg]; exact hu
  have := corner_frame hu' V (s := s) (t := t) (x1 := x1) (y1 := y1) (x2 := -x2) (y2 := -y2) (α := α) hs ht h1
    (by nlinarith) hα0 hα1 (by rw [Real.cos_pi_sub]; linarith) (by rw [Real.sin_pi_sub]; linarith)
  rw [vv_neg] at this
  have e1 : V - s • (x1 • -u + y1 • -vv u) = V + s • (x1 • u + y1 • vv u) := by module
  have e2 : V + t • ((-x2) • -u + (-y2) • -vv u) = V + t • (x2 • u + y2 • vv u) := by module
  rw [e1, e2] at this
  exact this

theorem succ_frame {u : Plane} (hu : ‖u‖ = 1) {p V q : Plane} {d : ℝ} (hd : 0 < d) (hpu : p - V = d • u) (hq : q ≠ V) :
    fx V u q = ‖q - V‖ * Real.cos (intAngle3 p V q) ∧ fy V u q = ‖q - V‖ * Real.sin (intAngle3 p V q) := by
  have hp : p ≠ V := by
    intro h
    rw [h, sub_self] at hpu
    rcases smul_eq_zero.mp hpu.symm with h0 | h0
    · exact hd.ne' h0
    · rw [h0, norm_zero] at hu; norm_num at hu
  have hVp : V - p = (-d) • u := by
    have : V - p = -(p - V) := by abel
    rw [this, hpu, neg_smul]
  have hn : ‖V - p‖ = d := by
    rw [hVp, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hd]
  have hlam : 0 < ‖q - V‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq)
  obtain ⟨hc, hs⟩ := turn_cos_sin p V q hp hq
  rw [hn, hVp] at hc hs
  rw [Real.cos_pi_sub, real_inner_smul_left] at hc
  have hcrs : crs ((-d) • u) (q - V) = (-d) * crs u (q - V) := by
    unfold crs; simp only [PiLp.smul_apply, smul_eq_mul]; ring
  rw [Real.sin_pi_sub, hcrs] at hs
  have hD : d * ‖q - V‖ ≠ 0 := by positivity
  constructor
  · unfold fx
    rw [real_inner_comm]
    field_simp at hc
    linarith
  · unfold fy
    have e : ⟪q - V, vv u⟫ = - crs u (q - V) := by
      rw [inner_eq]; unfold crs; simp [vv_0, vv_1]; ring
    rw [e]
    field_simp at hs
    linarith

theorem intAngle3_lt_two_pi (p V q : Plane) (hp : p ≠ V) (hq : q ≠ V) : intAngle3 p V q < 2 * Real.pi := by
  have hpi := Real.pi_pos
  have hc0 : cornerAngle p V q ≤ Real.pi := EuclideanGeometry.angle_le_pi _ _ _
  have hc1 : 0 ≤ cornerAngle p V q := EuclideanGeometry.angle_nonneg _ _ _
  unfold intAngle3
  split_ifs with h
  · linarith
  · push_neg at h
    have hs := sin_cornerAngle p V q
    have hcrs : crs (V - p) (q - V) ≠ 0 := by rw [← Wk48.oriP_eq_crs]; exact h.ne
    have hpos : 0 < |crs (V - p) (q - V)| := abs_pos.mpr hcrs
    have hnn : 0 < ‖p - V‖ * ‖q - V‖ :=
      mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hp)) (norm_pos_iff.mpr (sub_ne_zero.mpr hq))
    have hsin : 0 < Real.sin (cornerAngle p V q) := by
      by_contra hle
      push_neg at hle
      nlinarith
    have : 0 < cornerAngle p V q := by
      by_contra h0
      push_neg at h0
      have : cornerAngle p V q = 0 := le_antisymm h0 hc1
      rw [this, Real.sin_zero] at hsin
      exact lt_irrefl _ hsin
    linarith

end Erdos634.Draft.Wk53
