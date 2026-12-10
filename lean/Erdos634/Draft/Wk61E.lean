import Erdos634.Draft.Wk61D
import Erdos634.Draft.Wk53D

/-!
# Wk61E: DCG 19 Theorem 3, Case I fan: the convex polygon `C` as a `ConvPoly (k+2)` in a plane frame, and its half-plane description (atom T3-2b, part 5)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case I.
Frame `(V, u, vv u)` (`vv u` the clockwise perpendicular, as in Lemma 8): the picture point `(x, y)` of Wk61B is the plane point with frame coordinates `(-x, y)` (a mirror image, so that
the counterclockwise listing `c_0, ..., c_{k+1}` of the picture is the counterclockwise listing in the plane).
* `polyConv`: a `ConvPoly M` from frame coordinates (generalizes `Wk50.quadConv`).
* `fanC h hu V : ConvPoly (k+2)` with `v i = fpt V u (-vx i) (vy i)`: **the convex `(k+2)`-gon `C` of the print, for every `k >= 3` and all `l, c > 0` with `k gamma = pi`**.
* `fanC_carrier_iff`: `z in C.carrier` iff `NN i (-(fx z), fy z) <= RR i` for all `i <= k + 1` (the `k + 2` half-planes).
-/

namespace Erdos634.Draft.Wk61

open scoped Classical RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk50 Erdos634.Draft.Wk51
open Erdos634.Draft.Wk38 (trapCoords frImg cotR TrapDec IsSymTrap)
open Real FanDat

/-- a strictly convex polygon from frame coordinates -/
noncomputable def polyConv {M : ℕ} [NeZero M] {u : Plane} (hu : ‖u‖ = 1) (V : Plane) (hM : 3 ≤ M) (px py : Fin M → ℝ)
    (h : ∀ i j : Fin M, j ≠ i → j ≠ i + 1 →
      0 < (py (i + 1) - py i) * (px j - px i) - (px (i + 1) - px i) * (py j - py i)) : ConvPoly M where
  v := fun i => fpt V u (px i) (py i)
  three_le := hM
  left := fun i j h1 h2 => by
    show 0 < cross2 (fpt V u (px (i + 1)) (py (i + 1)) - fpt V u (px i) (py i)) (fpt V u (px j) (py j) - fpt V u (px i) (py i))
    rw [cross2_fpt hu]
    exact h i j h1 h2

section
variable {k : ℕ} {γ l c : ℝ}

theorem fin_succ_val (i : Fin (k + 2)) : ((i + 1 : Fin (k + 2)) : ℕ) = nxt k i.val := by
  rw [Fin.val_add_one]
  unfold nxt
  have : (i = Fin.last (k + 1)) ↔ i.val = k + 1 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact Fin.ext h
  by_cases hi : i = Fin.last (k + 1)
  · rw [if_pos hi, if_pos (this.1 hi)]
  · rw [if_neg hi, if_neg (fun h => hi (this.2 h))]

/-- the cross product of edge `i` with an arbitrary picture point equals `L (R - N)` -/
theorem cross_eq (h : FanDat k γ l c) {i : ℕ} (hi : i ≤ k + 1) (x y : ℝ) :
    (vx c l γ k (nxt k i) - vx c l γ k i) * (y - vy c l γ k i) - (vy c l γ k (nxt k i) - vy c l γ k i) * (x - vx c l γ k i) =
      LL c l γ k i * (RR c l γ k i - NN γ i x y) := by
  rw [edge_x h hi, edge_y h hi]
  have e2 := edge_line h hi
  unfold NN at e2 ⊢
  linear_combination (LL c l γ k i) * e2

theorem fan_left (h : FanDat k γ l c) :
    ∀ i j : Fin (k + 2), j ≠ i → j ≠ i + 1 →
      0 < ((fun i : Fin (k + 2) => vy c l γ k i.val) (i + 1) - (fun i : Fin (k + 2) => vy c l γ k i.val) i) *
          ((fun i : Fin (k + 2) => -vx c l γ k i.val) j - (fun i : Fin (k + 2) => -vx c l γ k i.val) i) -
        ((fun i : Fin (k + 2) => -vx c l γ k i.val) (i + 1) - (fun i : Fin (k + 2) => -vx c l γ k i.val) i) *
          ((fun i : Fin (k + 2) => vy c l γ k i.val) j - (fun i : Fin (k + 2) => vy c l γ k i.val) i) := by
  intro i j h1 h2
  have hs := fin_succ_val (k := k) i
  have hji : j.val ≠ i.val := fun e => h1 (Fin.ext e)
  have hjn : j.val ≠ nxt k i.val := fun e => h2 (Fin.ext (by rw [hs]; exact e))
  have := conv_cross h (i := i.val) (j := j.val) (by omega) (by omega) hji hjn
  simp only [hs]
  linarith

/-- **the convex `(k+2)`-gon `C`** of the fan, in the plane frame `(V, u, vv u)` -/
noncomputable def fanC (h : FanDat k γ l c) {u : Plane} (hu : ‖u‖ = 1) (V : Plane) : ConvPoly (k + 2) :=
  polyConv hu V (by have := h.hk; omega) (fun i => -vx c l γ k i.val) (fun i => vy c l γ k i.val) (fan_left h)

theorem fanC_v (h : FanDat k γ l c) {u : Plane} (hu : ‖u‖ = 1) (V : Plane) (i : Fin (k + 2)) :
    (fanC h hu V).v i = fpt V u (-vx c l γ k i.val) (vy c l γ k i.val) := rfl

theorem fanC_carrier_iff (h : FanDat k γ l c) {u : Plane} (hu : ‖u‖ = 1) (V : Plane) (z : Plane) :
    z ∈ (fanC h hu V).carrier ↔ ∀ i : ℕ, i ≤ k + 1 → NN γ i (-(fx V u z)) (fy V u z) ≤ RR c l γ k i := by
  rw [Erdos634.Draft.Wk45B.mem_carrier_iff]
  constructor
  · intro hz i hi
    have h0 := hz ⟨i, by omega⟩
    rw [fanC_v, fanC_v, oriP_fco V u hu] at h0
    have hs := fin_succ_val (k := k) ⟨i, by omega⟩
    simp only [hs] at h0
    have key := cross_eq h hi (-(fx V u z)) (fy V u z)
    have hL := LL_pos h hi
    have : 0 ≤ LL c l γ k i * (RR c l γ k i - NN γ i (-(fx V u z)) (fy V u z)) := by
      rw [← key]; nlinarith
    have := nonneg_of_mul_nonneg_right this hL
    linarith
  · intro hz i
    rw [fanC_v, fanC_v, oriP_fco V u hu]
    have hs := fin_succ_val (k := k) i
    simp only [hs]
    have hi : i.val ≤ k + 1 := by omega
    have key := cross_eq h hi (-(fx V u z)) (fy V u z)
    have hL := LL_pos h hi
    have h1 := hz i.val hi
    have : 0 ≤ LL c l γ k i.val * (RR c l γ k i.val - NN γ i.val (-(fx V u z)) (fy V u z)) :=
      mul_nonneg hL.le (by linarith)
    rw [← key] at this
    nlinarith

end

end Erdos634.Draft.Wk61
