import Erdos634.Draft.Wk64F
import Erdos634.Draft.Wk62E

/-!
# Wk64G: placing a simple polygon `Q` on a side of `P`: the extended loop `A'` (generic chain form; atom T3-2c-c, part 1)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3 (the polygons `A'`).
`Wk62.fan_surgery_loop` for an arbitrary simple loop `Q : SimpleLoop (M+2)` whose first and last vertices lie on the side line and whose other vertices lie strictly above it
(`fy > 0`), instead of the convex fan `C`.  The chain is `gW Q j = vNP Q (M+1-j)` (`w_0 = q_{M+1}`, ..., `w_{M+1} = q_0`).  Hypotheses: the side `[v_{n-1}, v_0] = [O + d u, O - d u]`,
`fx (q_0) < fx (q_{M+1})` inside `(-d, d)`, `fy q_0 = fy q_{M+1} = 0 < fy q_i` (`1 <= i <= M`), and a clearance radius `rho0` (the old edges `[v_j, v_{j+1}]`, `j + 2 <= n`, are at distance `>= rho0` from `O`, all `q_i` within `B < rho0`).
`chain_surgery_loop`: `exists P' : SimpleLoop (n + M + 2)` with vertices `extVL P (gW Q)`.
-/

namespace Erdos634.Draft.Wk64

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk61 Erdos634.Draft.Wk62 Real

section
variable {M : ℕ}

/-- the chain `w_j = q_{M+1-j}` -/
noncomputable def gW (Q : SimpleLoop (M + 2)) (j : ℕ) : Plane := vNP Q (M + 1 - j)

theorem gW_zero (Q : SimpleLoop (M + 2)) : gW Q 0 = vNP Q (M + 1) := by unfold gW; rw [Nat.sub_zero]
theorem gW_last (Q : SimpleLoop (M + 2)) : gW Q (M + 1) = vNP Q 0 := by unfold gW; rw [Nat.sub_self]

theorem gW_adj (Q : SimpleLoop (M + 2)) {j : ℕ} (hj : j + 1 ≤ M) :
    segment ℝ (gW Q j) (gW Q (j + 1)) ∩ segment ℝ (gW Q (j + 1)) (gW Q (j + 2)) = {gW Q (j + 1)} := by
  have := adjP Q (M - j - 1)
  have e1 : M - j - 1 + 1 = M - j := by omega
  have e2 : M - j - 1 + 2 = M - j + 1 := by omega
  rw [e1, e2] at this
  unfold gW
  have f1 : M + 1 - j = M - j + 1 := by omega
  have f2 : M + 1 - (j + 1) = M - j := by omega
  have f3 : M + 1 - (j + 2) = M - j - 1 := by omega
  rw [f1, f2, f3, segment_symm ℝ (vNP Q (M - j + 1)) (vNP Q (M - j)),
    segment_symm ℝ (vNP Q (M - j)) (vNP Q (M - j - 1)), Set.inter_comm]
  exact this

theorem gW_non (Q : SimpleLoop (M + 2)) {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ M) :
    Disjoint (segment ℝ (gW Q i) (gW Q (i + 1))) (segment ℝ (gW Q j) (gW Q (j + 1))) := by
  have := nonadjP Q (i := M - j) (j := M - i) (by omega) (by omega) (by omega)
  have e1 : M - i = M + 1 - (i + 1) := by omega
  have e2 : M - i + 1 = M + 1 - i := by omega
  have e3 : M - j = M + 1 - (j + 1) := by omega
  have e4 : M - j + 1 = M + 1 - j := by omega
  unfold gW
  rw [← e1, ← e3]
  rw [e2, e4] at this
  rw [segment_symm ℝ (vNP Q (M + 1 - i)) (vNP Q (M - i)),
    segment_symm ℝ (vNP Q (M + 1 - j)) (vNP Q (M - j))]
  exact this.symm

end

section
variable {n : ℕ} [NeZero n] {M : ℕ}

theorem chain_surgery_loop (P : SimpleLoop n) (hn3 : 3 ≤ n) (Q : SimpleLoop (M + 2)) {u : Plane} (hu : ‖u‖ = 1) (O : Plane)
    {d ρ0 B : ℝ} (hd : 0 < d)
    (hv0 : vNP P n = fpt O u (-d) 0) (hvn : vNP P (n - 1) = fpt O u d 0)
    (hy0 : fy O u (vNP Q 0) = 0) (hyM : fy O u (vNP Q (M + 1)) = 0)
    (hypos : ∀ i, 1 ≤ i → i ≤ M → 0 < fy O u (vNP Q i))
    (hxlt : fx O u (vNP Q 0) < fx O u (vNP Q (M + 1))) (hxa : fx O u (vNP Q (M + 1)) < d) (hxb : -d < fx O u (vNP Q 0))
    (hρ : ∀ j, j + 2 ≤ n → ∀ z ∈ segment ℝ (vNP P j) (vNP P (j + 1)), ρ0 ≤ ‖z - O‖)
    (hB : B < ρ0) (hBq : ∀ i, i ≤ M + 1 → ‖vNP Q i - O‖ ≤ B) :
    ∃ P' : SimpleLoop (n + M + 2), P'.v = fun j : Fin (n + M + 2) => Erdos634.Draft.Wk61.extVL P (gW Q) j.val := by
  have fxn : fx O u (vNP P (n - 1)) = d := by rw [hvn, fx_fpt hu]
  have fyn : fy O u (vNP P (n - 1)) = 0 := by rw [hvn, fy_fpt hu]
  have fx0 : fx O u (vNP P n) = -d := by rw [hv0, fx_fpt hu]
  have fy0 : fy O u (vNP P n) = 0 := by rw [hv0, fy_fpt hu]
  set xa := fx O u (vNP Q (M + 1)) with hxa'
  set xb := fx O u (vNP Q 0) with hxb'
  have fa : fy O u (gW Q 0) = 0 := by rw [gW_zero]; exact hyM
  have fb : fx O u (gW Q 0) = xa := by rw [gW_zero]
  have fc : fy O u (gW Q (M + 1)) = 0 := by rw [gW_last]; exact hy0
  have fe : fx O u (gW Q (M + 1)) = xb := by rw [gW_last]
  have gpos : ∀ j, 1 ≤ j → j ≤ M → 0 < fy O u (gW Q j) := fun j h1 h2 => hypos (M + 1 - j) (by omega) (by omega)
  have hW0 : gW Q 0 = fpt O u xa 0 := by
    have := (fpt_fco hu O (gW Q 0)).symm
    rw [fa, fb] at this; exact this
  have hWl : gW Q (M + 1) = fpt O u xb 0 := by
    have := (fpt_fco hu O (gW Q (M + 1))).symm
    rw [fc, fe] at this; exact this
  have mW0 : gW Q 0 ∈ segment ℝ (vNP P (n - 1)) (vNP P n) := by
    rw [hW0, hvn, hv0]; exact side_pt u O hd (abs_le.mpr ⟨by linarith, hxa.le⟩)
  have mWl : gW Q (M + 1) ∈ segment ℝ (vNP P (n - 1)) (vNP P n) := by
    rw [hWl, hvn, hv0]; exact side_pt u O hd (abs_le.mpr ⟨hxb.le, by linarith⟩)
  have pos1 : 0 < fy O u (gW Q 1) := gpos 1 le_rfl (by
    have : 1 ≤ M := by
      by_contra hM
      have hM0 : M = 0 := by omega
      subst hM0
      have := Q.three_le
      omega
    exact this)
  have SaZ : ∀ z ∈ segment ℝ (vNP P (n - 1)) (gW Q 0), fy O u z = 0 := fun z hz => fy_seg_zero fyn fa hz
  have SaG : ∀ z ∈ segment ℝ (vNP P (n - 1)) (gW Q 0), xa ≤ fx O u z :=
    fun z hz => fx_seg_ge (by rw [fxn]; exact hxa.le) (by rw [fb]) hz
  have SbZ : ∀ z ∈ segment ℝ (gW Q (M + 1)) (vNP P n), fy O u z = 0 := fun z hz => fy_seg_zero fc fy0 hz
  have SbL : ∀ z ∈ segment ℝ (gW Q (M + 1)) (vNP P n), fx O u z ≤ xb :=
    fun z hz => fx_seg_le (by rw [fe]) (by rw [fx0]; linarith) hz
  have hM1 : 1 ≤ M := by
    by_contra hM
    have hM0 : M = 0 := by omega
    subst hM0
    have := Q.three_le
    omega
  refine simpleLoop_extL P (gW Q) hn3 (M := M) ?_ ?_ ?_ ?_ ?_ (fun j hj => gW_adj Q hj)
    (fun i j hij hjk => gW_non Q hij hjk) ?_ ?_ ?_ ?_ ?_
  · exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) mW0
  · exact (convex_segment _ _).segment_subset mWl (right_mem_segment ℝ _ _)
  · intro hm
    have := fx_seg_ge (V := O) (u := u) (m := xa) (by rw [fxn]; exact hxa.le) (by rw [fb]) hm
    rw [fx0] at this; linarith
  · intro hm
    have := fx_seg_le (V := O) (u := u) (m := xb) (by rw [fe]) (by rw [fx0]; linarith) hm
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
    rcases (by omega : j + 1 ≤ M ∨ j = M) with hj | hj
    · have := fy_seg_pos (gpos j hj1 (by omega)) (gpos (j + 1) (by omega) hj) hzC
      have := SaZ z hzA
      linarith
    · have e1 : gW Q j = gW Q M := congrArg _ hj
      have e2 : gW Q (j + 1) = gW Q (M + 1) := congrArg _ (by omega)
      rw [e1, e2, segment_symm] at hzC
      have hz0 := SaZ z hzA
      have hzz := fy_seg_end fc (gpos M hM1 le_rfl) hzC hz0
      have := SaG z hzA
      rw [hzz, fe] at this
      linarith
  · -- hbM
    apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩, ?_⟩
    rintro z ⟨hz1, hz2⟩
    rw [segment_symm] at hz1
    exact fy_seg_end fc (gpos M hM1 le_rfl) hz1 (SbZ z hz2)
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
    · have := fy_seg_pos (gpos j hj1 (by omega)) (gpos (j + 1) (by omega) hj) hzC
      linarith
  · -- hold_ch
    intro j hj i hi
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have h1 := hρ j hj z hz1
    have h2 : ‖z - O‖ ≤ B := seg_norm_le (hBq _ (by omega)) (hBq _ (by omega)) hz2
    linarith

end

end Erdos634.Draft.Wk64
