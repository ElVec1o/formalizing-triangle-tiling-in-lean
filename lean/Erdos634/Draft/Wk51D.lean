import Erdos634.Draft.Wk51C

/-!
# Wk51D: the step sums of `A` and of the reduced polygon `A'` (DCG 19 Lemma 7, atoms R4b/R4c, polygon part)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
With `N = M + 3` vertices of `A` and `m = q + 1` trapezoids:
* `sumA`: `2 pi windP A z = SP(V_0,V_1) + SP(V_1,V_2) + RR + SP(V_{N-1},V_0)` where `RR = sum_{x<M} SP(V_{x+2}, V_{x+3})` is the part shared with `A'`;
* `sumA'`: `2 pi windP A' z = ZZ q + SP(U_2, V_2) + RR + SP(V_{N-1}, U_1)` with `U_1 = zX 0`, `U_2 = zW m` and `ZZ q` the zig-zag steps (`Wk51B`).
-/

namespace Erdos634.Draft.Wk51

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49 Erdos634.Draft.Wk50
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

section
variable {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool}

/-- the steps `V_2 V_3, ..., V_{N-2} V_{N-1}` shared by `A` and `A'` -/
noncomputable def RR (z : Plane) (B : PolyA γ δ) (M : ℕ) : ℝ := ∑ x ∈ Finset.range M, SP z (vN B (x + 2)) (vN B (x + 3))

theorem vN_zero' (B : PolyA γ δ) : vN B 0 = B.P.v 0 := by unfold vN; simp

theorem sumA (z : Plane) {M : ℕ} (hN : B.N = M + 3) :
    2 * Real.pi * windP B.P.v z = SP z (vN B 0) (vN B 1) + SP z (vN B 1) (vN B 2) + RR z B M + SP z (vN B (M + 2)) (vN B 0) := by
  rw [windP_eq_SP]
  have e : ∑ i : Fin B.N, SP z (B.P.v i) (B.P.v (i + 1)) = ∑ k ∈ Finset.range B.N, SP z (vN B k) (vN B (k + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => SP z (vN B k) (vN B (k + 1))) B.N]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h1 : vN B i.val = B.P.v i := by unfold vN; rw [Fin.cast_val_eq_self]
    have h2 : vN B (i.val + 1) = B.P.v (i + 1) := by rw [vN_succ, Fin.cast_val_eq_self]
    rw [h1, h2]
  have h3 : vN B (M + 3) = vN B 0 := by rw [← hN, vN_N, vN_zero']
  rw [e, hN, Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ']
  unfold RR
  rw [h3]
  simp only [zero_add]
  ring

/-- the step function of `A'` on natural indices -/
noncomputable def gN (z : Plane) (B : PolyA γ δ) (m : ℕ) (k : ℕ) : ℝ :=
  SP z (newV B m k) (newV B m (if k + 1 < nn B m then k + 1 else 0))

theorem sumA'_nat (z : Plane) (B : PolyA γ δ) (m : ℕ) :
    ∑ i : Fin (nn B m), SP z (newVF B m i) (newVF B m (i + 1)) = ∑ k ∈ Finset.range (nn B m), gN z B m k := by
  have h2 : 2 ≤ nn B m := by have := nn_ge B m; omega
  rw [← Fin.sum_univ_eq_sum_range (gN z B m) (nn B m)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold gN newVF
  rw [fin_nx h2]

variable {m : ℕ}

theorem gN_lt (H : RedOK B y t m) (z : Plane) {k : ℕ} (hk : k + 1 < 2 * m) :
    gN z B m k = SP z (zig (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ k) (zig (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ (k + 1)) := by
  have := nn_ge B m
  unfold gN
  rw [if_pos (by omega), newV_lt B (by omega), newV_lt B hk]

theorem gN_mid (H : RedOK B y t m) (z : Plane) {M : ℕ} (hN : B.N = M + 3) {q : ℕ} (hm : m = q + 1) :
    gN z B m (2 * q + 1) = SP z (zW (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ m) (vN B 2) := by
  have := nn_ge B m
  unfold gN
  rw [if_pos (by omega), newV_lt B (by omega), newV_ge B (by omega)]
  have e1 : zig (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ (2 * q + 1) = zW (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ (q + 1) :=
    zig_odd _ _ _ _ q
  have e2 : 2 * q + 1 + 1 + 2 - 2 * m = 2 := by omega
  rw [e1, e2, hm]

theorem gN_tail (H : RedOK B y t m) (z : Plane) {M : ℕ} (hN : B.N = M + 3) {x : ℕ} (hx : x < M) :
    gN z B m (2 * m + x) = SP z (vN B (x + 2)) (vN B (x + 3)) := by
  have hn : nn B m = M + 1 + 2 * m := by unfold nn; omega
  unfold gN
  rw [hn, if_pos (by omega), newV_ge B (by omega), newV_ge B (by omega)]
  have e1 : 2 * m + x + 2 - 2 * m = x + 2 := by omega
  have e2 : 2 * m + x + 1 + 2 - 2 * m = x + 3 := by omega
  rw [e1, e2]

theorem gN_last (H : RedOK B y t m) (z : Plane) {M : ℕ} (hN : B.N = M + 3) :
    gN z B m (2 * m + M) = SP z (vN B (M + 2)) (zX (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ 0) := by
  have hn : nn B m = M + 1 + 2 * m := by unfold nn; omega
  have hm := H.hm
  unfold gN
  rw [hn, if_neg (by omega), newV_ge B (by omega), newV_lt B (by omega), zig_zero]
  have e1 : 2 * m + M + 2 - 2 * m = M + 2 := by omega
  rw [e1]

theorem sumA' (H : RedOK B y t m) (z : Plane) {M q : ℕ} (hN : B.N = M + 3) (hm : m = q + 1) :
    2 * Real.pi * windP (newVF B m) z =
      ZZ z (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ q + SP z (zW (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ m) (vN B 2) + RR z B M +
        SP z (vN B (M + 2)) (zX (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ 0) := by
  rw [windP_eq_SP, sumA'_nat]
  have hn : nn B m = (2 * q + 1) + (M + 2) := by unfold nn; omega
  rw [hn, Finset.sum_range_add, Finset.sum_range_succ' (fun x => gN z B m (2 * q + 1 + x)) (M + 1),
    Finset.sum_range_succ (fun x => gN z B m (2 * q + 1 + (x + 1))) M]
  have h1 : ∑ k ∈ Finset.range (2 * q + 1), gN z B m k = ZZ z (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ q := by
    unfold ZZ
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have := Finset.mem_range.mp hk
    exact gN_lt H z (by omega)
  have h2 : ∑ x ∈ Finset.range M, gN z B m (2 * q + 1 + (x + 1)) = RR z B M := by
    unfold RR
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have := Finset.mem_range.mp hx
    rw [show 2 * q + 1 + (x + 1) = 2 * m + x by omega]
    exact gN_tail H z hN this
  have h3 := gN_mid H z hN hm
  have h4 := gN_last H z hN
  rw [show 2 * q + 1 + (M + 1) = 2 * m + M by omega, h4, h2, h1]
  simp only [add_zero] at h3 ⊢
  rw [h3]
  ring

end

end Erdos634.Draft.Wk51
