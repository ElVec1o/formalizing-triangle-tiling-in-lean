import Erdos634.Draft.Wk62C

/-!
# Wk62D: DCG 19 Theorem 3, Case I: the placed fan satisfies the hypotheses of `Wk61.simpleLoop_extL`; the new simple loop `A'` (atom T3-3b, part 4)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case I (the polygon `A'`).
`fan_surgery_loop`: let `P : SimpleLoop n` (`n >= 3`) have the side `[v_{n-1}, v_0] = [O + d u, O - d u]` (`d > 0`), let `FanDat k gamma l c`, `b = bb < d`, `rho^k b < d` (the fan base `[-b, rho^k b]` lies inside the side),
and let `rho0 > 0` bound from below the distance from `O` to the edges `[v_j, v_{j+1}]`, `j + 2 <= n`, with `BB < rho0` (the fan lies within `rho0` of `O`).
Then there is `P' : SimpleLoop (n + k + 2)` with the vertices `v_0, ..., v_{n-1}, w_0 = Q, w_1 = o_k, ..., w_k = o_1, w_{k+1} = P_2` (`chainW`).
-/

namespace Erdos634.Draft.Wk62

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk61 Real FanDat

theorem side_pt (u O : Plane) {d x : ℝ} (hd : 0 < d) (hx : |x| ≤ d) :
    fpt O u x 0 ∈ segment ℝ (fpt O u d 0) (fpt O u (-d) 0) := by
  have h1 := (abs_le.mp hx).1
  have h2 := (abs_le.mp hx).2
  have hd2 : (2 * d) ≠ 0 := by positivity
  refine ⟨(x + d) / (2 * d), (d - x) / (2 * d), div_nonneg (by linarith) (by positivity),
    div_nonneg (by linarith) (by positivity), by field_simp; ring, ?_⟩
  unfold fpt
  match_scalars <;> field_simp <;> ring

section
variable {n : ℕ} [NeZero n] {k : ℕ} {γ l c : ℝ}

theorem fan_surgery_loop (P : SimpleLoop n) (hn3 : 3 ≤ n) (h : FanDat k γ l c) {u : Plane} (hu : ‖u‖ = 1) (O : Plane)
    {d ρ0 : ℝ} (hd : 0 < d)
    (hv0 : vNP P n = fpt O u (-d) 0) (hvn : vNP P (n - 1) = fpt O u d 0)
    (hb : bb c l γ < d) (hrb : rho c l γ ^ k * bb c l γ < d)
    (hρ : ∀ j, j + 2 ≤ n → ∀ z ∈ segment ℝ (vNP P j) (vNP P (j + 1)), ρ0 ≤ ‖z - O‖) (hBρ : BB c l γ k < ρ0) :
    ∃ P' : SimpleLoop (n + k + 2), P'.v = fun j : Fin (n + k + 2) => Erdos634.Draft.Wk61.extVL P (chainW h hu O) j.val := by
  have hbp := h.bb_pos
  have hq := rhob_pos h
  have fxn : fx O u (vNP P (n - 1)) = d := by rw [hvn, fx_fpt hu]
  have fyn : fy O u (vNP P (n - 1)) = 0 := by rw [hvn, fy_fpt hu]
  have fx0 : fx O u (vNP P n) = -d := by rw [hv0, fx_fpt hu]
  have fy0 : fy O u (vNP P n) = 0 := by rw [hv0, fy_fpt hu]
  have hW0 : chainW h hu O 0 = fpt O u (rho c l γ ^ k * bb c l γ) 0 := by
    rw [chain_pt h hu O (by omega), Nat.sub_zero, vx_last, vy_last, neg_neg]
  have hWl : chainW h hu O (k + 1) = fpt O u (-bb c l γ) 0 := by
    rw [chain_pt h hu O le_rfl, Nat.sub_self, vx_zero, vy_zero]
  have mW0 : chainW h hu O 0 ∈ segment ℝ (vNP P (n - 1)) (vNP P n) := by
    rw [hW0, hvn, hv0]; exact side_pt u O hd (by rw [abs_of_pos hq]; exact hrb.le)
  have mWl : chainW h hu O (k + 1) ∈ segment ℝ (vNP P (n - 1)) (vNP P n) := by
    rw [hWl, hvn, hv0]; exact side_pt u O hd (by rw [abs_neg, abs_of_pos hbp]; exact hb.le)
  have fa := chain_zero_fy h hu O
  have fb := chain_zero_fx h hu O
  have fc := chain_last_fy h hu O
  have fe := chain_last_fx h hu O
  have pos1 : 0 < fy O u (chainW h hu O 1) := chain_fy_pos h hu O le_rfl (by have := h.hk; omega)
  have SaZ : ∀ z ∈ segment ℝ (vNP P (n - 1)) (chainW h hu O 0), fy O u z = 0 := fun z hz => fy_seg_zero fyn fa hz
  have SaG : ∀ z ∈ segment ℝ (vNP P (n - 1)) (chainW h hu O 0), rho c l γ ^ k * bb c l γ ≤ fx O u z :=
    fun z hz => fx_seg_ge (by rw [fxn]; exact hrb.le) (by rw [fb]) hz
  have SbZ : ∀ z ∈ segment ℝ (chainW h hu O (k + 1)) (vNP P n), fy O u z = 0 := fun z hz => fy_seg_zero fc fy0 hz
  have SbL : ∀ z ∈ segment ℝ (chainW h hu O (k + 1)) (vNP P n), fx O u z ≤ -bb c l γ :=
    fun z hz => fx_seg_le (by rw [fe]) (by rw [fx0]; linarith) hz
  refine simpleLoop_extL P (chainW h hu O) hn3 (M := k) ?_ ?_ ?_ ?_ ?_ (fun j hj => chain_adj h hu O hj)
    (fun i j hij hjk => chain_non h hu O hij hjk) ?_ ?_ ?_ ?_ ?_
  · exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) mW0
  · exact (convex_segment _ _).segment_subset mWl (right_mem_segment ℝ _ _)
  · intro hm
    have := fx_seg_ge (V := O) (u := u) (m := rho c l γ ^ k * bb c l γ) (by rw [fxn]; exact hrb.le) (by rw [fb]) hm
    rw [fx0] at this; linarith
  · intro hm
    have := fx_seg_le (V := O) (u := u) (m := -bb c l γ) (by rw [fe]) (by rw [fx0]; linarith) hm
    rw [fxn] at this; linarith
  · rw [Set.disjoint_left]
    intro z hzA hzB
    have := SaG z hzA
    have := SbL z hzB
    linarith
  · -- ha0
    apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩, ?_⟩
    rintro z ⟨hz1, hz2⟩
    exact fy_seg_end fa pos1 hz2 (SaZ z hz1)
  · -- ha_ch
    intro j hj1 hjk
    rw [Set.disjoint_left]
    intro z hzA hzC
    rcases (by omega : j + 1 ≤ k ∨ j = k) with hj | hj
    · have := fy_seg_pos (chain_fy_pos h hu O hj1 (by omega)) (chain_fy_pos h hu O (by omega) hj) hzC
      have := SaZ z hzA
      linarith
    · have e1 : chainW h hu O j = chainW h hu O k := congrArg _ hj
      have e2 : chainW h hu O (j + 1) = chainW h hu O (k + 1) := congrArg _ (by omega)
      rw [e1, e2, segment_symm] at hzC
      have hz0 := SaZ z hzA
      have hzz := fy_seg_end fc (chain_fy_pos h hu O (by have := h.hk; omega) le_rfl) hzC hz0
      have := SaG z hzA
      rw [hzz, fe] at this
      linarith
  · -- hbM
    apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩, ?_⟩
    rintro z ⟨hz1, hz2⟩
    rw [segment_symm] at hz1
    exact fy_seg_end fc (chain_fy_pos h hu O (by have := h.hk; omega) le_rfl) hz1 (SbZ z hz2)
  · -- hb_ch
    intro j hj
    rw [Set.disjoint_left]
    intro z hzC hzB
    have hz0 := SbZ z hzB
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · have hzz := fy_seg_end fa pos1 hzC hz0
      have := SbL z hzB
      rw [hzz, fb] at this
      linarith
    · have := fy_seg_pos (chain_fy_pos h hu O hj1 (by omega)) (chain_fy_pos h hu O (by omega) hj) hzC
      linarith
  · -- hold_ch
    intro j hj i hi
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have := hρ j hj z hz1
    have := chain_seg_norm_le h hu O hi hz2
    linarith

end

end Erdos634.Draft.Wk62
