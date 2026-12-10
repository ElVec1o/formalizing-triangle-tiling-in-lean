import Erdos634.Draft.Wk51Q

/-!
# Wk51R: heights along the zig-zag (DCG 19 Lemma 7, atom R5s, part 1: the zig-zag is a simple path)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
Frame `(V, u, l, gamma)` with `h = l sin gamma > 0`.  `fy_zig k = ((k+1)/2) h`: the zig-zag vertex `zig k` has height `hz k = ((k + 1) / 2) h` (`zig (2j) = X_j` at `j h`, `zig (2j+1) = W_{j+1}` at `(j+1) h`),
so the edges `L_j = zig (2j) zig (2j+1)` climb by `h` and the edges `R_{j+1} = zig (2j+1) zig (2j+2)` are horizontal.
* `edge_height`: a point of the edge `zig k, zig (k+1)` has height between `hgt k` and `hgt (k+1)`.
* `L_ends`: on `L_j` a point at height `j h` is `X_j`, at height `(j+1) h` is `W_{j+1}`.
-/

namespace Erdos634.Draft.Wk51

open scoped Classical RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49 Erdos634.Draft.Wk50

/-- height of the `k`-th zig-zag vertex -/
noncomputable def hgt (ℓ γ : ℝ) (k : ℕ) : ℝ := (((k + 1) / 2 : ℕ) : ℝ) * (ℓ * Real.sin γ)

theorem zX_fpt (V u : Plane) (ℓ γ : ℝ) (j : ℕ) :
    zX V u ℓ γ j = fpt V u (j * ℓ * Real.cos γ + bq ℓ γ) (j * (ℓ * Real.sin γ)) := by
  unfold zX fpt; rw [show (j : ℝ) * ℓ * Real.sin γ = j * (ℓ * Real.sin γ) by ring]

theorem zW_fpt (V u : Plane) (ℓ γ : ℝ) (j : ℕ) :
    zW V u ℓ γ j = fpt V u (j * ℓ * Real.cos γ + bq ℓ γ - 2 * ℓ * Real.cos γ) (j * (ℓ * Real.sin γ)) := by
  unfold zW fpt; rw [show (j : ℝ) * ℓ * Real.sin γ = j * (ℓ * Real.sin γ) by ring]

theorem fy_zig {u : Plane} (hu : ‖u‖ = 1) (V : Plane) (ℓ γ : ℝ) (k : ℕ) : fy V u (zig V u ℓ γ k) = hgt ℓ γ k := by
  unfold zig hgt
  split_ifs with h
  · rw [zX_fpt, fy_fpt hu]
    have : (k + 1) / 2 = k / 2 := by omega
    rw [this]
  · rw [zW_fpt, fy_fpt hu]

theorem fx_zX {u : Plane} (hu : ‖u‖ = 1) (V : Plane) (ℓ γ : ℝ) (j : ℕ) :
    fx V u (zX V u ℓ γ j) = j * ℓ * Real.cos γ + bq ℓ γ := by rw [zX_fpt, fx_fpt hu]

theorem fx_zW {u : Plane} (hu : ‖u‖ = 1) (V : Plane) (ℓ γ : ℝ) (j : ℕ) :
    fx V u (zW V u ℓ γ j) = j * ℓ * Real.cos γ + bq ℓ γ - 2 * ℓ * Real.cos γ := by rw [zW_fpt, fx_fpt hu]

/-- a point of a segment has frame coordinates the same convex combination of those of the end points -/
theorem frame_seg {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {a b z : Plane} (hz : z ∈ segment ℝ a b) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ fx V u z = (1 - θ) * fx V u a + θ * fx V u b ∧ fy V u z = (1 - θ) * fy V u a + θ * fy V u b := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  refine ⟨t, ht, by linarith, ?_, ?_⟩
  · unfold fx
    have : s = 1 - t := by linarith
    subst this
    simp only [inner_sub_left, inner_add_left, inner_smul_left]
    simp; ring
  · unfold fy
    have : s = 1 - t := by linarith
    subst this
    simp only [inner_sub_left, inner_add_left, inner_smul_left]
    simp; ring

theorem eq_of_fco {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {a b : Plane} (hx : fx V u a = fx V u b) (hy : fy V u a = fy V u b) : a = b := by
  rw [← fpt_fco hu V a, ← fpt_fco hu V b, hx, hy]

theorem hgt_mono (ℓ γ : ℝ) (hh : 0 < ℓ * Real.sin γ) {k l : ℕ} (h : k ≤ l) : hgt ℓ γ k ≤ hgt ℓ γ l := by
  unfold hgt
  apply mul_le_mul_of_nonneg_right _ hh.le
  exact_mod_cast Nat.div_le_div_right (by omega)

theorem hgt_even (ℓ γ : ℝ) (j : ℕ) : hgt ℓ γ (2 * j) = j * (ℓ * Real.sin γ) := by
  unfold hgt
  have : (2 * j + 1) / 2 = j := by omega
  rw [this]

theorem hgt_odd (ℓ γ : ℝ) (j : ℕ) : hgt ℓ γ (2 * j + 1) = (j + 1) * (ℓ * Real.sin γ) := by
  unfold hgt
  have : (2 * j + 1 + 1) / 2 = j + 1 := by omega
  rw [this]; push_cast; ring

theorem edge_height {u : Plane} (hu : ‖u‖ = 1) (V : Plane) (ℓ γ : ℝ) (hh : 0 < ℓ * Real.sin γ) (k : ℕ) {z : Plane}
    (hz : z ∈ segment ℝ (zig V u ℓ γ k) (zig V u ℓ γ (k + 1))) : hgt ℓ γ k ≤ fy V u z ∧ fy V u z ≤ hgt ℓ γ (k + 1) := by
  obtain ⟨θ, h0, h1, -, hy⟩ := frame_seg hu V hz
  rw [fy_zig hu, fy_zig hu] at hy
  have hm := hgt_mono ℓ γ hh (Nat.le_succ k)
  rw [hy]
  constructor <;> nlinarith

/-- on a climbing edge `L_j` the end points are the only points at the extreme heights -/
theorem L_low {u : Plane} (hu : ‖u‖ = 1) (V : Plane) (ℓ γ : ℝ) (hh : 0 < ℓ * Real.sin γ) (j : ℕ) {z : Plane}
    (hz : z ∈ segment ℝ (zig V u ℓ γ (2 * j)) (zig V u ℓ γ (2 * j + 1))) (hy : fy V u z = hgt ℓ γ (2 * j)) :
    z = zig V u ℓ γ (2 * j) := by
  obtain ⟨θ, h0, h1, hx, hy'⟩ := frame_seg hu V hz
  rw [fy_zig hu, fy_zig hu, hgt_even, hgt_odd] at hy'
  rw [hgt_even] at hy
  have hθ : θ = 0 := by
    have : θ * (ℓ * Real.sin γ) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hh.ne'
  subst hθ
  exact eq_of_fco hu V (by rw [hx]; ring) (by rw [hy, fy_zig hu, hgt_even])

theorem L_high {u : Plane} (hu : ‖u‖ = 1) (V : Plane) (ℓ γ : ℝ) (hh : 0 < ℓ * Real.sin γ) (j : ℕ) {z : Plane}
    (hz : z ∈ segment ℝ (zig V u ℓ γ (2 * j)) (zig V u ℓ γ (2 * j + 1))) (hy : fy V u z = hgt ℓ γ (2 * j + 1)) :
    z = zig V u ℓ γ (2 * j + 1) := by
  obtain ⟨θ, h0, h1, hx, hy'⟩ := frame_seg hu V hz
  rw [fy_zig hu, fy_zig hu, hgt_even, hgt_odd] at hy'
  rw [hgt_odd] at hy
  have hθ : θ = 1 := by
    have : (1 - θ) * (ℓ * Real.sin γ) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hh.ne'
  subst hθ
  exact eq_of_fco hu V (by rw [hx]; ring) (by rw [hy, fy_zig hu, hgt_odd])

end Erdos634.Draft.Wk51
