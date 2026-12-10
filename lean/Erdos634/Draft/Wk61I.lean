import Erdos634.Draft.Wk61H

/-!
# Wk61I: DCG 19 Theorem 3, Case I: `TrapDec` of the convex `(k+2)`-gon `C` (atom T3-2b CLOSED, final part)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case I.
* `NN_inner`: `NN i (-(fx z), fy z) = <mu_i, z> - <mu_i, V>` with the unit vector `mu_i = sin(th i) u + cos(th i) vv u`.
* `SS_disjoint`: for `m < n < k` the interiors of `SS m` and `SS n` are disjoint.
* **`fan_trapDec`**: for `FanDat k gamma l c` (`k >= 3`, `k gamma = pi`, `l, c > 0`) and every plane frame, `TrapDec gamma delta (fanC h hu V).carrier k` for every `delta`:
  the convex polygon `C` with `k + 2` vertices is a union of `k` symmetric trapezoids with pairwise disjoint interiors (the print's fan `T_1, ..., T_k`).
-/

namespace Erdos634.Draft.Wk61

open scoped Classical RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk50 Erdos634.Draft.Wk51
open Erdos634.Draft.Wk38 (trapCoords frImg cotR TrapDec IsSymTrap)
open Real FanDat

noncomputable def muF (u : Plane) (φ : ℝ) : Plane := (Real.sin φ) • u + (Real.cos φ) • vv u

theorem NN_inner {u : Plane} (hu : ‖u‖ = 1) (γ : ℝ) (i : ℕ) (V z : Plane) :
    NN γ i (-(fx V u z)) (fy V u z) = ⟪muF u (th γ i), z⟫ - ⟪muF u (th γ i), V⟫ := by
  rw [← inner_sub_right]
  unfold muF NN fx fy
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm u, real_inner_comm (vv u)]
  ring

theorem norm_muF {u : Plane} (hu : ‖u‖ = 1) (φ : ℝ) : ‖muF u φ‖ = 1 := by
  apply norm_one_of_sq (norm_nonneg _)
  unfold muF
  rw [norm_comb hu]
  nlinarith [Real.sin_sq_add_cos_sq φ]

section
variable {k : ℕ} {γ l c : ℝ}

theorem SS_disjoint (h : FanDat k γ l c) {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {m n : ℕ} (hmn : m < n) (hn : n + 1 ≤ k) :
    Disjoint (interior (SS c l γ V u m)) (interior (SS c l γ V u n)) := by
  have hμ : muF u (th γ (m + 2)) ≠ 0 := by
    intro h0
    have := norm_muF hu (th γ (m + 2))
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have h1 : SS c l γ V u m ⊆ {z | ⟪muF u (th γ (m + 2)), z⟫ ≤ ⟪muF u (th γ (m + 2)), V⟫} := by
    intro z hz
    have := inTrap_sep1 h ((mem_SS hu V m z).1 hz)
    rw [NN_inner hu] at this
    show ⟪muF u (th γ (m + 2)), z⟫ ≤ ⟪muF u (th γ (m + 2)), V⟫
    linarith
  have h2 : SS c l γ V u n ⊆ {z | ⟪-muF u (th γ (m + 2)), z⟫ ≤ -⟪muF u (th γ (m + 2)), V⟫} := by
    intro z hz
    have := inTrap_sep2 h hmn hn ((mem_SS hu V n z).1 hz)
    rw [NN_inner hu] at this
    show ⟪-muF u (th γ (m + 2)), z⟫ ≤ -⟪muF u (th γ (m + 2)), V⟫
    rw [inner_neg_left]
    linarith
  have i1 := Erdos634.Draft.Wk38.interior_subset_lt hμ h1
  have i2 := Erdos634.Draft.Wk38.interior_subset_lt (neg_ne_zero.2 hμ) h2
  rw [Set.disjoint_left]
  intro z hz1 hz2
  have a1 := i1 hz1
  have a2 := i2 hz2
  simp only [Set.mem_setOf_eq, inner_neg_left] at a1 a2
  linarith

theorem fan_trapDec (h : FanDat k γ l c) {u : Plane} (hu : ‖u‖ = 1) (V : Plane) (δ : ℝ) :
    TrapDec γ δ (fanC h hu V).carrier k := by
  refine ⟨(Finset.range k).image (SS c l γ V u), ?_, ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simp)
  · intro T hT
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 hT
    exact isSymTrap_SS h hu V δ m
  · rw [fan_carrier_eq h hu V]
    ext z
    simp only [Set.mem_sUnion, Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨T, ⟨m, hm, rfl⟩, hz⟩
      exact ⟨m, hm, hz⟩
    · rintro ⟨m, hm, hz⟩
      exact ⟨SS c l γ V u m, ⟨m, hm, rfl⟩, hz⟩
  · intro T hT T' hT' hne
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hT
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hT'
    rw [Finset.mem_range] at hm hn
    have hmn : m ≠ n := fun e => hne (by rw [e])
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact SS_disjoint h hu V hlt (by omega)
    · exact (SS_disjoint h hu V hgt (by omega)).symm

end

end Erdos634.Draft.Wk61
