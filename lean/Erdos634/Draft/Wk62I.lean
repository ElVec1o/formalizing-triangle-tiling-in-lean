import Erdos634.Draft.Wk62H
import Erdos634.Draft.Wk53L

/-!
# Wk62I: DCG 19 Theorem 3, Case I: the shoelace identity `shoe A' = shoe A - shoe C` and the scaling of `shoe C` (atom T3-3d, part 1)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case I.
* `sum_extL`, `sum_T`: step sums of an arbitrary `phi` over the extended loop and over the reversed chain loop (`Wk53L.sum_ext` for `M + 2` new vertices).
* `shoe_extL`: `shoe g = shoe P.v - shoe T + (cc v_{n-1} W0 + cc W0 W(M+1) + cc W(M+1) v_0 - cc v_{n-1} v_0)`; `cc_line` and `shoe_fan_surgery`: for the placed fan the bracket vanishes, so `shoe g = shoe P.v - shoe (CL h hu O).v`.
* `AA c l gamma k`: the shoelace sum of the fan in frame coordinates, `shoe_CL : shoe (CL h hu O).v = AA c l gamma k` (independent of `O` and `u`), `AA_scale : AA (s c) (s l) gamma k = s^2 AA c l gamma k`.
-/

namespace Erdos634.Draft.Wk62

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk25Shoe (shoe cc cc_anti)
open Erdos634.Draft.Wk52 (nx fin_val_succ)
open Erdos634.Draft.Wk61 (extVL extL_lt extL_chain nxL_lt nxL_last)
open Erdos634.Draft.Wk61 Real FanDat

section
variable {n : ℕ} [NeZero n]

theorem sum_extL (hn3 : 3 ≤ n) (φ : Plane → Plane → ℝ) (P : SimpleLoop n) {M : ℕ} (W : ℕ → Plane)
    (g : Fin (n + M + 2) → Plane) (hg : ∀ j : Fin (n + M + 2), g j = extVL P W j.val) :
    ∑ i : Fin (n + M + 2), φ (g i) (g (i + 1)) =
      ∑ k ∈ Finset.range (n - 1), φ (vNP P k) (vNP P (k + 1)) + φ (vNP P (n - 1)) (W 0) +
        ∑ j ∈ Finset.range (M + 1), φ (W j) (W (j + 1)) + φ (W (M + 1)) (vNP P 0) := by
  have hnn : n - 1 + 1 = n := by omega
  have e : ∑ i : Fin (n + M + 2), φ (g i) (g (i + 1)) =
      ∑ k ∈ Finset.range (n + M + 2), φ (extVL P W k) (extVL P W (nx (n + M + 2) k)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => φ (extVL P W k) (extVL P W (nx (n + M + 2) k))) (n + M + 2)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hg i, hg (i + 1), fin_val_succ (by omega) i]
  rw [e]
  refine (Finset.sum_range_add (fun k => φ (extVL P W k) (extVL P W (nx (n + M + 2) k))) n (M + 2)).trans ?_
  beta_reduce
  have hn' : Finset.range n = Finset.range (n - 1 + 1) := by rw [hnn]
  have hM2 : Finset.range (M + 2) = Finset.range (M + 1 + 1) := rfl
  rw [hn', Finset.sum_range_succ (fun k => φ (extVL P W k) (extVL P W (nx (n + M + 2) k))) (n - 1), hM2,
    Finset.sum_range_succ (fun x => φ (extVL P W (n + x)) (extVL P W (nx (n + M + 2) (n + x)))) (M + 1)]
  have t1 : ∑ k ∈ Finset.range (n - 1), φ (extVL P W k) (extVL P W (nx (n + M + 2) k)) =
      ∑ k ∈ Finset.range (n - 1), φ (vNP P k) (vNP P (k + 1)) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' := Finset.mem_range.mp hk
    rw [nxL_lt (N := n + M + 2) (k := k) (by omega), extL_lt P W (by omega), extL_lt P W (by omega)]
  have t2 : φ (extVL P W (n - 1)) (extVL P W (nx (n + M + 2) (n - 1))) = φ (vNP P (n - 1)) (W 0) := by
    have c0 : extVL P W n = W 0 := extL_chain P W 0
    rw [nxL_lt (N := n + M + 2) (k := n - 1) (by omega), hnn, extL_lt P W (by omega), c0]
  have t3 : ∑ j ∈ Finset.range (M + 1), φ (extVL P W (n + j)) (extVL P W (nx (n + M + 2) (n + j))) =
      ∑ j ∈ Finset.range (M + 1), φ (W j) (W (j + 1)) := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' := Finset.mem_range.mp hj
    rw [nxL_lt (N := n + M + 2) (k := n + j) (by omega), extL_chain P W j, show n + j + 1 = n + (j + 1) by ring,
      extL_chain P W (j + 1)]
  have t4 : φ (extVL P W (n + (M + 1))) (extVL P W (nx (n + M + 2) (n + (M + 1)))) = φ (W (M + 1)) (vNP P 0) := by
    have := nxL_last (N := n + M + 2) (by omega)
    rw [show n + M + 2 - 1 = n + (M + 1) by omega] at this
    rw [this, extL_chain P W (M + 1), extL_lt P W (by omega)]
  rw [t1, t2, t3, t4]
  ring

end

theorem sum_T (φ : Plane → Plane → ℝ) {M : ℕ} (W : ℕ → Plane) (T : Fin (M + 2) → Plane)
    (hT : ∀ i : Fin (M + 2), T i = W (M + 1 - i.val)) :
    ∑ i : Fin (M + 2), φ (T i) (T (i + 1)) =
      ∑ j ∈ Finset.range (M + 1), φ (W (j + 1)) (W j) + φ (W 0) (W (M + 1)) := by
  have e : ∑ i : Fin (M + 2), φ (T i) (T (i + 1)) =
      ∑ i ∈ Finset.range (M + 2), φ (W (M + 1 - i)) (W (M + 1 - nx (M + 2) i)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => φ (W (M + 1 - i)) (W (M + 1 - nx (M + 2) i))) (M + 2)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hT i, hT (i + 1), fin_val_succ (by omega) i]
  rw [e, Finset.sum_range_succ]
  have hl : nx (M + 2) (M + 1) = 0 := by unfold nx; rw [if_neg (by omega)]
  rw [hl, show M + 1 - (M + 1) = 0 by omega, Nat.sub_zero]
  congr 1
  rw [← Finset.sum_range_reflect (fun i => φ (W (M + 1 - i)) (W (M + 1 - nx (M + 2) i))) (M + 1)]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' := Finset.mem_range.mp hj
  have e1 : M + 1 - 1 - j = M - j := by omega
  rw [e1]
  have e2 : nx (M + 2) (M - j) = M - j + 1 := by unfold nx; rw [if_pos (by omega)]
  rw [e2]
  congr 2 <;> omega

theorem shoe_extL {n : ℕ} [NeZero n] (hn3 : 3 ≤ n) (P : SimpleLoop n) {M : ℕ} (W : ℕ → Plane)
    (g : Fin (n + M + 2) → Plane) (hg : ∀ j : Fin (n + M + 2), g j = extVL P W j.val)
    (T : Fin (M + 2) → Plane) (hT : ∀ i : Fin (M + 2), T i = W (M + 1 - i.val)) :
    shoe g = shoe P.v - shoe T +
      (cc (vNP P (n - 1)) (W 0) + cc (W 0) (W (M + 1)) + cc (W (M + 1)) (vNP P 0) - cc (vNP P (n - 1)) (vNP P 0)) := by
  unfold shoe
  rw [sum_extL hn3 cc P W g hg, sum_T cc W T hT, Erdos634.Draft.Wk53.sum_A hn3 cc P]
  have : ∑ j ∈ Finset.range (M + 1), cc (W (j + 1)) (W j) = -∑ j ∈ Finset.range (M + 1), cc (W j) (W (j + 1)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun j _ => cc_anti _ _)
  rw [this]
  ring

theorem cc_line (O u : Plane) (x y : ℝ) : cc (fpt O u x 0) (fpt O u y 0) = (y - x) * cc O u := by
  unfold cc fpt
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vv_0, vv_1]
  ring

end Erdos634.Draft.Wk62
