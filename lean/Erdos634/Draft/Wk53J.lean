import Erdos634.Draft.Wk53I

/-!
# Wk53J: the winding identity of the vertex deletion (DCG 19 Lemma 8): `windP A = windP A' + windP T` off the three edge sets

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 8.
`wind_ext`: `P : SimpleLoop n` (`n >= 3`), the extended loop `g = v_0 .. v_{n-1}, X, Z, Y` and a 4-cycle `T = (X, v_0, Y, Z)` with `X` on the side `[v_{n-1}, v_0]`: for every `z` off the segments
`[v_{n-1}, v_0]`, `[X, Z]`, `[Z, Y]`, `[Y, v_0]` one has `windP P z = windP g z + windP T z`.  Proof: the steps `SP` (principal angles) of `A`, `A'`, `T` cancel except the collinear triple
`v_{n-1}, X, v_0` (`SP_split`) and the three double steps `X Z`, `Z Y`, `Y v_0` (`SP_antisymm`).
-/

namespace Erdos634.Draft.Wk53

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk50 Erdos634.Draft.Wk51
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)
open Erdos634.Draft.Wk52 (nx)

theorem wind_ext {n : ℕ} [NeZero n] (hn3 : 3 ≤ n) (P : SimpleLoop n) (X Z Y : Plane) (g : Fin (n + 3) → Plane)
    (hg : ∀ j : Fin (n + 3), g j = extV P X Z Y j.val) (T : Fin 4 → Plane) (h0 : T 0 = X) (h1 : T 1 = vNP P 0) (h2 : T 2 = Y) (h3 : T 3 = Z)
    (hX : X ∈ segment ℝ (vNP P (n - 1)) (vNP P 0)) {z : Plane} (hzA : z ∉ segment ℝ (vNP P (n - 1)) (vNP P 0))
    (hzb : z ∉ segment ℝ X Z) (hzc : z ∉ segment ℝ Z Y) (hzd : z ∉ segment ℝ Y (vNP P 0)) :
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
  have sg : ∑ i : Fin (n + 3), SP z (g i) (g (i + 1)) =
      ∑ k ∈ Finset.range (n - 1), SP z (vNP P k) (vNP P (k + 1)) + SP z (vNP P (n - 1)) X + SP z X Z + SP z Z Y + SP z Y (vNP P 0) := by
    have e : ∑ i : Fin (n + 3), SP z (g i) (g (i + 1)) =
        ∑ k ∈ Finset.range (n + 3), SP z (extV P X Z Y k) (extV P X Z Y (nx (n + 3) k)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => SP z (extV P X Z Y k) (extV P X Z Y (nx (n + 3) k))) (n + 3)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hg i, hg (i + 1), Erdos634.Draft.Wk52.fin_val_succ (by omega) i]
    have hr : Finset.range (n + 3) = Finset.range (n - 1 + 1 + 1 + 1 + 1) := by congr 1; omega
    rw [e, hr, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have t1 : ∑ k ∈ Finset.range (n - 1), SP z (extV P X Z Y k) (extV P X Z Y (nx (n + 3) k)) =
        ∑ k ∈ Finset.range (n - 1), SP z (vNP P k) (vNP P (k + 1)) := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk' := Finset.mem_range.mp hk
      rw [nx_lt3 (n := n) (k := k) (by omega), ext_lt P X Z Y (by omega), ext_lt P X Z Y (by omega)]
    have t2 : SP z (extV P X Z Y (n - 1)) (extV P X Z Y (nx (n + 3) (n - 1))) = SP z (vNP P (n - 1)) X := by
      rw [nx_lt3 (n := n) (k := n - 1) (by omega), hnn, ext_lt P X Z Y (by omega), ext_n]
    have t3 : SP z (extV P X Z Y (n - 1 + 1)) (extV P X Z Y (nx (n + 3) (n - 1 + 1))) = SP z X Z := by
      rw [hnn, nx_lt3 (n := n) (k := n) (by omega), ext_n, ext_n1]
    have t4 : SP z (extV P X Z Y (n - 1 + 1 + 1)) (extV P X Z Y (nx (n + 3) (n - 1 + 1 + 1))) = SP z Z Y := by
      rw [hnn, nx_lt3 (n := n) (k := n + 1) (by omega), ext_n1, ext_n2]
    have t5 : SP z (extV P X Z Y (n - 1 + 1 + 1 + 1)) (extV P X Z Y (nx (n + 3) (n - 1 + 1 + 1 + 1))) = SP z Y (vNP P 0) := by
      rw [show n - 1 + 1 + 1 + 1 = n + 2 by omega, nx_last3, ext_n2, ext_lt P X Z Y (by omega)]
    rw [t1, t2, t3, t4, t5]
  have sT : ∑ i : Fin 4, SP z (T i) (T (i + 1)) = SP z X (vNP P 0) + SP z (vNP P 0) Y + SP z Y Z + SP z Z X := by
    rw [Fin.sum_univ_four]
    have e1 : T ((0 : Fin 4) + 1) = T 1 := rfl
    have e2 : T ((1 : Fin 4) + 1) = T 2 := rfl
    have e3 : T ((2 : Fin 4) + 1) = T 3 := rfl
    have e4 : T ((3 : Fin 4) + 1) = T 0 := rfl
    rw [e1, e2, e3, e4, h0, h1, h2, h3]
  have hsp : SP z (vNP P (n - 1)) X + SP z X (vNP P 0) = SP z (vNP P (n - 1)) (vNP P 0) := SP_split hX hzA
  have a1 := SP_antisymm hzb
  have a2 := SP_antisymm hzc
  have a3 := SP_antisymm hzd
  have key : 2 * Real.pi * windP P.v z = 2 * Real.pi * (windP g z + windP T z) := by
    rw [mul_add, windP_eq_SP, windP_eq_SP, windP_eq_SP, sA, sg, sT]
    linarith
  exact mul_left_cancel₀ (by positivity) key

end Erdos634.Draft.Wk53
