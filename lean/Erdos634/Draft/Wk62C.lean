import Erdos634.Draft.Wk62B
import Erdos634.Draft.Wk61E
import Erdos634.Draft.Wk45A

/-!
# Wk62C: DCG 19 Theorem 3, Case I: the chain `w_0 = Q, w_1 = o_k, ..., w_k = o_1, w_{k+1} = P_2` of the placed fan (atom T3-3b, part 3)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case I.
For the fan `C = fanC h hu O` in the frame `(O, u)`:
* `chainW h hu O j = vNP (convLoop C) (k + 1 - j)` (natural index, `vNP` of `Wk53F`);
* `chain_pt`: `chainW j = fpt O u (-x_{k+1-j}) (y_{k+1-j})` for `j <= k + 1`; `chain_fx`, `chain_fy`; `chain_fy_pos` (`1 <= j <= k`);
* `chain_adj`, `chain_non`: the chain edges `[w_j, w_{j+1}]`, `j <= k`, form a simple path (from `Wk45A.convLoop`, `adjP`, `nonadjP`);
* `chain_norm_le`: every chain edge lies in the closed ball `BB` around `O`.
-/

namespace Erdos634.Draft.Wk62

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk52 (fin_cast_val)
open Erdos634.Draft.Wk61 Real FanDat

section
variable {k : ℕ} {γ l c : ℝ}

/-- the simple loop of the convex polygon `C` -/
noncomputable def CL (h : FanDat k γ l c) {u : Plane} (hu : ‖u‖ = 1) (O : Plane) : SimpleLoop (k + 2) :=
  Erdos634.Draft.Wk45A.convLoop (fanC h hu O)

/-- the chain `w_j = c_{k+1-j}`, natural-number index -/
noncomputable def chainW (h : FanDat k γ l c) {u : Plane} (hu : ‖u‖ = 1) (O : Plane) (j : ℕ) : Plane :=
  vNP (CL h hu O) (k + 1 - j)

theorem vtx_pt (h : FanDat k γ l c) {u : Plane} (hu : ‖u‖ = 1) (O : Plane) {i : ℕ} (hi : i ≤ k + 1) :
    vNP (CL h hu O) i = fpt O u (-vx c l γ k i) (vy c l γ k i) := by
  have e : vNP (CL h hu O) i = (fanC h hu O).v (i : Fin (k + 2)) := rfl
  rw [e, fanC_v, fin_cast_val (by omega)]

theorem chain_pt (h : FanDat k γ l c) {u : Plane} (hu : ‖u‖ = 1) (O : Plane) {j : ℕ} (hj : j ≤ k + 1) :
    chainW h hu O j = fpt O u (-vx c l γ k (k + 1 - j)) (vy c l γ k (k + 1 - j)) :=
  vtx_pt h hu O (by omega)

theorem chain_fx (h : FanDat k γ l c) {u : Plane} (hu : ‖u‖ = 1) (O : Plane) {j : ℕ} (hj : j ≤ k + 1) :
    fx O u (chainW h hu O j) = -vx c l γ k (k + 1 - j) := by
  rw [chain_pt h hu O hj, fx_fpt hu]

theorem chain_fy (h : FanDat k γ l c) {u : Plane} (hu : ‖u‖ = 1) (O : Plane) {j : ℕ} (hj : j ≤ k + 1) :
    fy O u (chainW h hu O j) = vy c l γ k (k + 1 - j) := by
  rw [chain_pt h hu O hj, fy_fpt hu]

theorem chain_fy_pos (h : FanDat k γ l c) {u : Plane} (hu : ‖u‖ = 1) (O : Plane) {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    0 < fy O u (chainW h hu O j) := by
  rw [chain_fy h hu O (by omega)]
  exact MY_pos h (by omega) (by omega)

theorem chain_zero_fy (h : FanDat k γ l c) {u : Plane} (hu : ‖u‖ = 1) (O : Plane) : fy O u (chainW h hu O 0) = 0 := by
  rw [chain_fy h hu O (by omega), Nat.sub_zero, vy_last]

theorem chain_zero_fx (h : FanDat k γ l c) {u : Plane} (hu : ‖u‖ = 1) (O : Plane) :
    fx O u (chainW h hu O 0) = rho c l γ ^ k * bb c l γ := by
  rw [chain_fx h hu O (by omega), Nat.sub_zero, vx_last, neg_neg]

theorem chain_last_fy (h : FanDat k γ l c) {u : Plane} (hu : ‖u‖ = 1) (O : Plane) : fy O u (chainW h hu O (k + 1)) = 0 := by
  rw [chain_fy h hu O le_rfl, Nat.sub_self, vy_zero]

theorem chain_last_fx (h : FanDat k γ l c) {u : Plane} (hu : ‖u‖ = 1) (O : Plane) :
    fx O u (chainW h hu O (k + 1)) = -bb c l γ := by
  rw [chain_fx h hu O le_rfl, Nat.sub_self, vx_zero]

theorem chain_adj (h : FanDat k γ l c) {u : Plane} (hu : ‖u‖ = 1) (O : Plane) {j : ℕ} (hj : j + 1 ≤ k) :
    segment ℝ (chainW h hu O j) (chainW h hu O (j + 1)) ∩ segment ℝ (chainW h hu O (j + 1)) (chainW h hu O (j + 2)) =
      {chainW h hu O (j + 1)} := by
  have := adjP (CL h hu O) (k - j - 1)
  have e1 : k - j - 1 + 1 = k - j := by omega
  have e2 : k - j - 1 + 2 = k - j + 1 := by omega
  rw [e1, e2] at this
  unfold chainW
  have f1 : k + 1 - j = k - j + 1 := by omega
  have f2 : k + 1 - (j + 1) = k - j := by omega
  have f3 : k + 1 - (j + 2) = k - j - 1 := by omega
  rw [f1, f2, f3, segment_symm ℝ (vNP (CL h hu O) (k - j + 1)) (vNP (CL h hu O) (k - j)),
    segment_symm ℝ (vNP (CL h hu O) (k - j)) (vNP (CL h hu O) (k - j - 1)), Set.inter_comm]
  exact this

theorem chain_non (h : FanDat k γ l c) {u : Plane} (hu : ‖u‖ = 1) (O : Plane) {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ k) :
    Disjoint (segment ℝ (chainW h hu O i) (chainW h hu O (i + 1))) (segment ℝ (chainW h hu O j) (chainW h hu O (j + 1))) := by
  have := nonadjP (CL h hu O) (i := k - j) (j := k - i) (by omega) (by omega) (by omega)
  have e1 : k - i = k + 1 - (i + 1) := by omega
  have e2 : k - i + 1 = k + 1 - i := by omega
  have e3 : k - j = k + 1 - (j + 1) := by omega
  have e4 : k - j + 1 = k + 1 - j := by omega
  unfold chainW
  rw [← e1, ← e3]
  rw [e2, e4] at this
  rw [segment_symm ℝ (vNP (CL h hu O) (k + 1 - i)) (vNP (CL h hu O) (k - i)),
    segment_symm ℝ (vNP (CL h hu O) (k + 1 - j)) (vNP (CL h hu O) (k - j))]
  exact this.symm

theorem chain_norm_le (h : FanDat k γ l c) {u : Plane} (hu : ‖u‖ = 1) (O : Plane) {j : ℕ} (hj : j ≤ k + 1) :
    ‖chainW h hu O j - O‖ ≤ BB c l γ k := by
  rw [chain_pt h hu O hj]
  refine le_trans (norm_fpt_le hu O _ _) ?_
  have := vert_le c l γ k (i := k + 1 - j) (by omega)
  rwa [abs_neg]

theorem chain_seg_norm_le (h : FanDat k γ l c) {u : Plane} (hu : ‖u‖ = 1) (O : Plane) {j : ℕ} (hj : j ≤ k) {z : Plane}
    (hz : z ∈ segment ℝ (chainW h hu O j) (chainW h hu O (j + 1))) : ‖z - O‖ ≤ BB c l γ k :=
  seg_norm_le (chain_norm_le h hu O (by omega)) (chain_norm_le h hu O (by omega)) hz

end

end Erdos634.Draft.Wk62
