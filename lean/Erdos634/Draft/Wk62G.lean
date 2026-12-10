import Erdos634.Draft.Wk62E
import Erdos634.Draft.Wk53J

/-!
# Wk62G: DCG 19 Theorem 3, Case I: the winding identity of the side surgery (atom T3-3c)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case I.
`wind_extL`: `P : SimpleLoop n` (`n >= 3`), `W : N -> Plane` a chain with `W 0` on the side `[v_{n-1}, v_0]` and `W (M+1)` on `[W 0, v_0]`; `g` the extended loop (`Wk61.extVL P W`, `n + M + 2` vertices) and `T` the loop
`W (M+1), W M, ..., W 0` (`M + 2` vertices, i.e. `C` listed counterclockwise: `c_i = W (M+1-i)`).  For `z` off the side and off the chain edges `[W j, W (j+1)]`, `j <= M`:
`windP P.v z = windP g z + windP T z`.  (Generalizes `Wk53J.wind_ext`, three new vertices, to `M + 2`.)
-/

namespace Erdos634.Draft.Wk62

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)
open Erdos634.Draft.Wk52 (nx fin_val_succ)
open Erdos634.Draft.Wk61 (extVL extL_lt extL_chain nxL_lt nxL_last)

theorem wind_extL {n : ℕ} [NeZero n] (hn3 : 3 ≤ n) (P : SimpleLoop n) {M : ℕ} (W : ℕ → Plane)
    (g : Fin (n + M + 2) → Plane) (hg : ∀ j : Fin (n + M + 2), g j = extVL P W j.val)
    (T : Fin (M + 2) → Plane) (hT : ∀ i : Fin (M + 2), T i = W (M + 1 - i.val))
    (hW0 : W 0 ∈ segment ℝ (vNP P (n - 1)) (vNP P 0)) (hmid : W (M + 1) ∈ segment ℝ (W 0) (vNP P 0))
    {z : Plane} (hzA : z ∉ segment ℝ (vNP P (n - 1)) (vNP P 0)) (hzc : ∀ j, j ≤ M → z ∉ segment ℝ (W j) (W (j + 1))) :
    windP P.v z = windP g z + windP T z := by
  have hnn : n - 1 + 1 = n := by omega
  have e0 : vNP P n = vNP P 0 := vNP_n0 P
  have sA : ∑ i : Fin n, SP z (P.v i) (P.v (i + 1)) =
      ∑ k ∈ Finset.range (n - 1), SP z (vNP P k) (vNP P (k + 1)) + SP z (vNP P (n - 1)) (vNP P 0) := by
    have e : ∑ i : Fin n, SP z (P.v i) (P.v (i + 1)) = ∑ k ∈ Finset.range n, SP z (vNP P k) (vNP P (k + 1)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => SP z (vNP P k) (vNP P (k + 1))) n]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have h1 : vNP P i.val = P.v i := by unfold vNP; rw [Fin.cast_val_eq_self]
      have h2 : vNP P (i.val + 1) = P.v (i + 1) := by rw [vNP_succ, Fin.cast_val_eq_self]
      rw [h1, h2]
    have hr : Finset.range n = Finset.range (n - 1 + 1) := by rw [hnn]
    rw [e, hr, Finset.sum_range_succ, hnn, e0]
  have sg : ∑ i : Fin (n + M + 2), SP z (g i) (g (i + 1)) =
      ∑ k ∈ Finset.range (n - 1), SP z (vNP P k) (vNP P (k + 1)) + SP z (vNP P (n - 1)) (W 0) +
        ∑ j ∈ Finset.range (M + 1), SP z (W j) (W (j + 1)) + SP z (W (M + 1)) (vNP P 0) := by
    have e : ∑ i : Fin (n + M + 2), SP z (g i) (g (i + 1)) =
        ∑ k ∈ Finset.range (n + M + 2), SP z (extVL P W k) (extVL P W (nx (n + M + 2) k)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => SP z (extVL P W k) (extVL P W (nx (n + M + 2) k))) (n + M + 2)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hg i, hg (i + 1), fin_val_succ (by omega) i]
    rw [e]
    refine (Finset.sum_range_add (fun k => SP z (extVL P W k) (extVL P W (nx (n + M + 2) k))) n (M + 2)).trans ?_
    beta_reduce
    have hn' : Finset.range n = Finset.range (n - 1 + 1) := by rw [hnn]
    have hM2 : Finset.range (M + 2) = Finset.range (M + 1 + 1) := rfl
    rw [hn', Finset.sum_range_succ (fun k => SP z (extVL P W k) (extVL P W (nx (n + M + 2) k))) (n - 1), hM2,
      Finset.sum_range_succ (fun x => SP z (extVL P W (n + x)) (extVL P W (nx (n + M + 2) (n + x)))) (M + 1)]
    have t1 : ∑ k ∈ Finset.range (n - 1), SP z (extVL P W k) (extVL P W (nx (n + M + 2) k)) =
        ∑ k ∈ Finset.range (n - 1), SP z (vNP P k) (vNP P (k + 1)) := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk' := Finset.mem_range.mp hk
      rw [nxL_lt (N := n + M + 2) (k := k) (by omega), extL_lt P W (by omega), extL_lt P W (by omega)]
    have t2 : SP z (extVL P W (n - 1)) (extVL P W (nx (n + M + 2) (n - 1))) = SP z (vNP P (n - 1)) (W 0) := by
      have c0 : extVL P W n = W 0 := extL_chain P W 0
      rw [nxL_lt (N := n + M + 2) (k := n - 1) (by omega), hnn, extL_lt P W (by omega), c0]
    have t3 : ∑ j ∈ Finset.range (M + 1), SP z (extVL P W (n + j)) (extVL P W (nx (n + M + 2) (n + j))) =
        ∑ j ∈ Finset.range (M + 1), SP z (W j) (W (j + 1)) := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj' := Finset.mem_range.mp hj
      rw [nxL_lt (N := n + M + 2) (k := n + j) (by omega), extL_chain P W j, show n + j + 1 = n + (j + 1) by ring,
        extL_chain P W (j + 1)]
    have t4 : SP z (extVL P W (n + (M + 1))) (extVL P W (nx (n + M + 2) (n + (M + 1)))) = SP z (W (M + 1)) (vNP P 0) := by
      have := nxL_last (N := n + M + 2) (by omega)
      rw [show n + M + 2 - 1 = n + (M + 1) by omega] at this
      rw [this, extL_chain P W (M + 1), extL_lt P W (by omega)]
    rw [t1, t2, t3, t4]
    ring
  have sT : ∑ i : Fin (M + 2), SP z (T i) (T (i + 1)) =
      ∑ j ∈ Finset.range (M + 1), SP z (W (j + 1)) (W j) + SP z (W 0) (W (M + 1)) := by
    have e : ∑ i : Fin (M + 2), SP z (T i) (T (i + 1)) =
        ∑ i ∈ Finset.range (M + 2), SP z (W (M + 1 - i)) (W (M + 1 - nx (M + 2) i)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => SP z (W (M + 1 - i)) (W (M + 1 - nx (M + 2) i))) (M + 2)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hT i, hT (i + 1), fin_val_succ (by omega) i]
    rw [e, Finset.sum_range_succ]
    have hl : nx (M + 2) (M + 1) = 0 := by unfold nx; rw [if_neg (by omega)]
    rw [hl, show M + 1 - (M + 1) = 0 by omega, Nat.sub_zero]
    congr 1
    rw [← Finset.sum_range_reflect (fun i => SP z (W (M + 1 - i)) (W (M + 1 - nx (M + 2) i))) (M + 1)]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' := Finset.mem_range.mp hj
    have e1 : M + 1 - 1 - j = M - j := by omega
    rw [e1]
    have e2 : nx (M + 2) (M - j) = M - j + 1 := by unfold nx; rw [if_pos (by omega)]
    rw [e2]
    congr 2 <;> omega
  have sub0 : segment ℝ (W 0) (vNP P 0) ⊆ segment ℝ (vNP P (n - 1)) (vNP P 0) :=
    (convex_segment _ _).segment_subset hW0 (by rw [← e0]; simpa [hnn] using right_mem_segment ℝ (vNP P (n - 1)) (vNP P n))
  have hsp1 : SP z (vNP P (n - 1)) (W 0) + SP z (W 0) (vNP P 0) = SP z (vNP P (n - 1)) (vNP P 0) := SP_split hW0 hzA
  have hsp2 : SP z (W 0) (W (M + 1)) + SP z (W (M + 1)) (vNP P 0) = SP z (W 0) (vNP P 0) :=
    SP_split hmid (fun h => hzA (sub0 h))
  have anti : ∑ j ∈ Finset.range (M + 1), (SP z (W j) (W (j + 1)) + SP z (W (j + 1)) (W j)) = 0 := by
    refine Finset.sum_eq_zero (fun j hj => ?_)
    exact SP_antisymm (hzc j (by have := Finset.mem_range.mp hj; omega))
  rw [Finset.sum_add_distrib] at anti
  have key : 2 * Real.pi * windP P.v z = 2 * Real.pi * (windP g z + windP T z) := by
    rw [mul_add, windP_eq_SP, windP_eq_SP, windP_eq_SP, sA, sg, sT]
    linarith
  exact mul_left_cancel₀ (by positivity) key

end Erdos634.Draft.Wk62
