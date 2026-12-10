import Erdos634.Draft.Wk53J

/-!
# Wk53K: index bookkeeping for interior angles, non-degeneracy and the clearance of the far edges (DCG 19 Lemma 8)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 8.
* `fin_val_pred`, `intAngle_nat`: for `v = fun i : Fin N => w i.val`, `intAngle v j = intAngle3 (w pred) (w j) (w succ)` with the cyclic natural-number neighbours.
* `ne_succ`: a counterclockwise `SimpleLoop` (`0 < shoe`) has `v j != v (j+1)` (`n >= 4`: injectivity; `n = 3`: a repeated vertex makes the shoelace sum vanish).
* `vNP_pred_ne`, `vNP_one_ne`: `v_{n-1} != v_0`, `v_1 != v_0`.
* `exists_clearance`: the edges `[v_k, v_{k+1}]`, `1 <= k <= n-2`, are at a positive distance `rho` from `v_0` (compact set missing `v_0`: `SimpleLoop.adj/nonadj`).
-/

namespace Erdos634.Draft.Wk53

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk50 Erdos634.Draft.Wk51
open Erdos634.Draft.Wk52 (nx fin_val_succ inj_simple)
open Erdos634.Draft.Wk25Shoe (shoe cc)

theorem fin_val_pred {N : ℕ} [NeZero N] (h2 : 2 ≤ N) (j : Fin N) : (j - 1).val = if j.val = 0 then N - 1 else j.val - 1 := by
  have h := fin_val_succ h2 (j - 1)
  rw [sub_add_cancel] at h
  unfold nx at h
  have hlt := (j - 1).isLt
  by_cases hc : (j - 1).val + 1 < N
  · rw [if_pos hc] at h; rw [if_neg (by omega)]; omega
  · rw [if_neg hc] at h; rw [if_pos h]; omega

theorem intAngle_nat {N : ℕ} [NeZero N] (h3 : 3 ≤ N) (w : ℕ → Plane) (j : Fin N) :
    intAngle (fun i : Fin N => w i.val) j =
      intAngle3 (w (if j.val = 0 then N - 1 else j.val - 1)) (w j.val) (w (nx N j.val)) := by
  rw [intAngle_eq]
  show intAngle3 (w (j - 1).val) (w j.val) (w (j + 1).val) = _
  rw [fin_val_pred (by omega) j, fin_val_succ (by omega) j]

theorem vNP_eq_val {n : ℕ} [NeZero n] (P : SimpleLoop n) : P.v = fun i : Fin n => vNP P i.val := by
  funext i; unfold vNP; rw [Fin.cast_val_eq_self]

theorem ne_succ {n : ℕ} [NeZero n] (P : SimpleLoop n) (hs : 0 < shoe P.v) (j : Fin n) : P.v j ≠ P.v (j + 1) := by
  have h3 := P.three_le
  rcases (by omega : n = 3 ∨ 4 ≤ n) with h | h
  · subst h
    intro heq
    have hz : shoe P.v = 0 := by
      unfold shoe
      rw [Fin.sum_univ_three]
      have e1 : (0 : Fin 3) + 1 = 1 := rfl
      have e2 : (1 : Fin 3) + 1 = 2 := rfl
      have e3 : (2 : Fin 3) + 1 = 0 := rfl
      rw [e1, e2, e3]
      fin_cases j
      · have : P.v 0 = P.v 1 := heq
        rw [← this]; unfold cc; ring
      · have : P.v 1 = P.v 2 := heq
        rw [← this]; unfold cc; ring
      · have : P.v 2 = P.v 0 := heq
        rw [← this]; unfold cc; ring
    linarith
  · intro heq
    have := inj_simple P h heq
    have h1 : (1 : Fin n) = 0 := by
      have : j + 1 = j + 0 := by rw [add_zero]; exact this.symm
      exact add_left_cancel this
    have := congrArg Fin.val h1
    rw [Fin.val_one', Fin.val_zero] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega

theorem vNP_pred_ne {n : ℕ} [NeZero n] (P : SimpleLoop n) (hs : 0 < shoe P.v) : vNP P (n - 1) ≠ vNP P 0 := by
  have h3 := P.three_le
  have e : ((n - 1 : ℕ) : Fin n) + 1 = 0 := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega), Fin.natCast_self]
  have := ne_succ P hs ((n - 1 : ℕ) : Fin n)
  rw [e] at this
  unfold vNP
  simpa using this

theorem vNP_one_ne {n : ℕ} [NeZero n] (P : SimpleLoop n) (hs : 0 < shoe P.v) : vNP P 1 ≠ vNP P 0 := by
  have := ne_succ P hs 0
  rw [zero_add] at this
  unfold vNP
  simpa using this.symm

theorem not_mem_far {n : ℕ} [NeZero n] (P : SimpleLoop n) (hs : 0 < shoe P.v) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ n) :
    vNP P 0 ∉ segment ℝ (vNP P k) (vNP P (k + 1)) := by
  intro h
  rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | h2
  · have := adjP P 0
    simp only [zero_add] at this
    have hm : vNP P 0 ∈ segment ℝ (vNP P 0) (vNP P 1) ∩ segment ℝ (vNP P 1) (vNP P 2) := ⟨left_mem_segment ℝ _ _, h⟩
    rw [this] at hm
    exact vNP_one_ne P hs (Set.mem_singleton_iff.mp hm).symm
  · have := nonadjP P (i := 0) (j := k) (by omega) (by omega) (by omega)
    exact Set.disjoint_left.mp this (left_mem_segment ℝ _ _) h

theorem exists_clearance {n : ℕ} [NeZero n] (P : SimpleLoop n) (hs : 0 < shoe P.v) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ k, 1 ≤ k → k + 2 ≤ n → ∀ z ∈ segment ℝ (vNP P k) (vNP P (k + 1)), ρ ≤ ‖z - vNP P 0‖ := by
  have h3 := P.three_le
  set K : Set Plane := ⋃ k ∈ Finset.Icc 1 (n - 2), segment ℝ (vNP P k) (vNP P (k + 1)) with hK
  have hKc : IsCompact K :=
    (Finset.finite_toSet (Finset.Icc 1 (n - 2))).isCompact_biUnion (fun k _ => Erdos634.Draft.LaczFormal4E.isCompact_seg _ _)
  have hKne : K.Nonempty := ⟨vNP P 1, Set.mem_biUnion (x := 1) (by simp; omega) (left_mem_segment ℝ _ _)⟩
  have hV : vNP P 0 ∉ K := by
    intro h
    obtain ⟨k, hk, hmem⟩ := Set.mem_iUnion₂.mp h
    have hk' := Finset.mem_Icc.mp hk
    exact not_mem_far P hs hk'.1 (by omega) hmem
  have hpos : 0 < Metric.infDist (vNP P 0) K := (hKc.isClosed.notMem_iff_infDist_pos hKne).mp hV
  refine ⟨Metric.infDist (vNP P 0) K, hpos, fun k h1 h2 z hz => ?_⟩
  have hzK : z ∈ K := Set.mem_biUnion (x := k) (Finset.mem_Icc.mpr ⟨h1, by omega⟩) hz
  have := Metric.infDist_le_dist_of_mem (x := vNP P 0) hzK
  rwa [dist_eq_norm, norm_sub_rev] at this

end Erdos634.Draft.Wk53
