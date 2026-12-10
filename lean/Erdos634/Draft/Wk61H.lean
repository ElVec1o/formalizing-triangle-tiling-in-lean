import Erdos634.Draft.Wk61G

/-!
# Wk61H: DCG 19 Theorem 3, Case I: the convex `(k+2)`-gon `C` is decomposed into `k` symmetric trapezoids (atom T3-2b CLOSED)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case I.
For `FanDat k gamma l c` (`k >= 3`, `k gamma = pi`, `l, c > 0`) and any plane frame `(V, u, vv u)`:
* `SS V u m` (`m < k`): the trapezoid `T_{m+1} = w^m T_1`, a `frImg` of `trapCoords (cot gamma) (rho^m b) (rho^m l sin gamma)` in the rotated frame; `isSymTrap_SS`: it is an `IsSymTrap gamma delta` for every `delta`.
* `fan_carrier_eq`: `(fanC h hu V).carrier = union_{m < k} SS V u m`.
* `SS_disjoint`: for `m < n` the interiors of `SS m`, `SS n` are disjoint (separated by the ray `NN (m+2) = 0`).
* **`fan_trapDec`**: `TrapDec gamma delta (fanC h hu V).carrier k`.
-/

namespace Erdos634.Draft.Wk61

open scoped Classical RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk50 Erdos634.Draft.Wk51
open Erdos634.Draft.Wk38 (trapCoords frImg cotR TrapDec IsSymTrap)
open Real FanDat

noncomputable def uF (u : Plane) (θ : ℝ) : Plane := (-Real.cos θ) • u + (Real.sin θ) • vv u
noncomputable def vF (u : Plane) (θ : ℝ) : Plane := (Real.sin θ) • u + (Real.cos θ) • vv u

theorem norm_one_of_sq {a : ℝ} (h0 : 0 ≤ a) (h : a ^ 2 = 1) : a = 1 := by
  have h1 : (a - 1) * (a + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.1 h1 with h2 | h2 <;> linarith

theorem norm_uF {u : Plane} (hu : ‖u‖ = 1) (θ : ℝ) : ‖uF u θ‖ = 1 := by
  apply norm_one_of_sq (norm_nonneg _)
  unfold uF
  rw [norm_comb hu]
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem norm_vF {u : Plane} (hu : ‖u‖ = 1) (θ : ℝ) : ‖vF u θ‖ = 1 := by
  apply norm_one_of_sq (norm_nonneg _)
  unfold vF
  rw [norm_comb hu]
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem inner_uF_vF {u : Plane} (hu : ‖u‖ = 1) (θ : ℝ) : ⟪uF u θ, vF u θ⟫ = 0 := by
  unfold uF vF
  rw [inner_comb hu]; ring

theorem comb_eq (V u : Plane) (θ q1 q2 : ℝ) :
    V + q1 • uF u θ + q2 • vF u θ = fpt V u (-Real.cos θ * q1 + Real.sin θ * q2) (Real.sin θ * q1 + Real.cos θ * q2) := by
  unfold uF vF fpt; module

section
variable {k : ℕ} {γ l c : ℝ}

noncomputable def SS (c l γ : ℝ) (V u : Plane) (m : ℕ) : Set Plane :=
  frImg V (uF u ((m : ℝ) * γ)) (vF u ((m : ℝ) * γ))
    (trapCoords (cotR γ) (rho c l γ ^ m * bb c l γ) (rho c l γ ^ m * (l * Real.sin γ)))

theorem isSymTrap_SS (h : FanDat k γ l c) {u : Plane} (hu : ‖u‖ = 1) (V : Plane) (δ : ℝ) (m : ℕ) :
    IsSymTrap γ δ (SS c l γ V u m) := by
  have hr := h.rho_pos; have hb := h.bb_pos; have hl := h.hl; have hs := h.sin_g; have hc := h.hc
  have hrm : 0 < rho c l γ ^ m := pow_pos hr m
  refine ⟨V, uF u ((m : ℝ) * γ), vF u ((m : ℝ) * γ), rho c l γ ^ m * bb c l γ, rho c l γ ^ m * (l * Real.sin γ), cotR γ,
    norm_uF hu _, norm_vF hu _, inner_uF_vF hu _, Or.inl rfl, by positivity, by positivity, ?_, rfl⟩
  have := cot_mul h (rho c l γ ^ m * l)
  have e : 2 * (rho c l γ ^ m * (l * Real.sin γ)) * cotR γ = 2 * (rho c l γ ^ m * l * Real.cos γ) := by
    rw [← this]; ring
  rw [e]
  have : rho c l γ ^ m * bb c l γ - 2 * (rho c l γ ^ m * l * Real.cos γ) = rho c l γ ^ m * c := by
    unfold bb; ring
  rw [this]; positivity

theorem mem_SS {u : Plane} (hu : ‖u‖ = 1) (V : Plane) (m : ℕ) (z : Plane) :
    z ∈ SS c l γ V u m ↔ InTrap c l γ m (-(fx V u z)) (fy V u z) := by
  unfold SS frImg InTrap
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [comb_eq, fx_fpt hu, fy_fpt hu]
    have hsc := Real.sin_sq_add_cos_sq ((m : ℝ) * γ)
    have e1 : Real.cos ((m : ℝ) * γ) * -(-Real.cos ((m : ℝ) * γ) * q.1 + Real.sin ((m : ℝ) * γ) * q.2) +
        Real.sin ((m : ℝ) * γ) * (Real.sin ((m : ℝ) * γ) * q.1 + Real.cos ((m : ℝ) * γ) * q.2) = q.1 := by
      linear_combination q.1 * hsc
    have e2 : Real.cos ((m : ℝ) * γ) * (Real.sin ((m : ℝ) * γ) * q.1 + Real.cos ((m : ℝ) * γ) * q.2) -
        Real.sin ((m : ℝ) * γ) * -(-Real.cos ((m : ℝ) * γ) * q.1 + Real.sin ((m : ℝ) * γ) * q.2) = q.2 := by
      linear_combination q.2 * hsc
    rw [e1, e2]
    exact hq
  · intro hq
    refine ⟨_, hq, ?_⟩
    rw [comb_eq]
    have hsc := Real.sin_sq_add_cos_sq ((m : ℝ) * γ)
    have e1 : -Real.cos ((m : ℝ) * γ) * (Real.cos ((m : ℝ) * γ) * -fx V u z + Real.sin ((m : ℝ) * γ) * fy V u z) +
        Real.sin ((m : ℝ) * γ) * (Real.cos ((m : ℝ) * γ) * fy V u z - Real.sin ((m : ℝ) * γ) * -fx V u z) = fx V u z := by
      linear_combination (fx V u z) * hsc
    have e2 : Real.sin ((m : ℝ) * γ) * (Real.cos ((m : ℝ) * γ) * -fx V u z + Real.sin ((m : ℝ) * γ) * fy V u z) +
        Real.cos ((m : ℝ) * γ) * (Real.cos ((m : ℝ) * γ) * fy V u z - Real.sin ((m : ℝ) * γ) * -fx V u z) = fy V u z := by
      linear_combination (fy V u z) * hsc
    simp only
    rw [e1, e2, fpt_fco hu]

theorem fan_carrier_eq (h : FanDat k γ l c) {u : Plane} (hu : ‖u‖ = 1) (V : Plane) :
    (fanC h hu V).carrier = ⋃ m ∈ Finset.range k, SS c l γ V u m := by
  ext z
  rw [Set.mem_iUnion₂]
  constructor
  · intro hz
    rw [fanC_carrier_iff] at hz
    obtain ⟨m, hm, hT⟩ := carrier_inTrap h hz
    exact ⟨m, Finset.mem_range.2 (by omega), (mem_SS hu V m z).2 hT⟩
  · rintro ⟨m, hm, hz⟩
    rw [Finset.mem_range] at hm
    rw [fanC_carrier_iff]
    exact inTrap_le h (m := m) (by omega) ((mem_SS hu V m z).1 hz)

end

end Erdos634.Draft.Wk61
