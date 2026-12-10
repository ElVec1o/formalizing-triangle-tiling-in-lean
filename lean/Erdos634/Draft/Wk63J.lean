import Erdos634.Draft.Wk63I

/-!
# Wk63J: DCG 19 Theorem 3, Case II: the spiral polygon `D` is a simple loop (atom T3-2c, part 9)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case II (the print does not check that `D` is a simple polygon).
**`D_loop`**: for `DD h gamma l c` and any frame `(O, u)` there is `P : SimpleLoop (2h+3)` (`k + 2` vertices, `k = 2h+1`) with vertices `fpt O u (vD i)`: the polygon `D` whose base `[Sv 0, Sv 1]` (the side segment `[S_1, S_2]`) is the last edge,
all other vertices having positive height (`yD_pos`).  Non-adjacent edges: `sepSS .. sepQQ, sepBase`; adjacent edges: `adjS .. adj_S0`.
-/

namespace Erdos634.Draft.Wk63

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk52 (nx simpleLoop_of_nat)
open Erdos634.Draft.Wk61 Real FanDat

section
variable {h : ℕ} {c l γ : ℝ} (H : DD h γ l c) {u : Plane} (hu : ‖u‖ = 1) (O : Plane)
include H

theorem yD_pos {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ 2 * h + 1) : 0 < (vD h c l γ i).2 := by
  have hh := H.hh
  have hl := ls_pos H
  by_cases a : i + 2 ≤ 2 * h + 1
  · rw [vD_S a]; exact Sv_y_pos H (by omega) (by omega)
  · by_cases b : i + 1 = 2 * h + 1
    · rw [vD_QK b, QvK_y H]; exact hl
    · rw [vD_Q0 (by omega), Qv0_y H]; exact hl

theorem nx_lt {n k : ℕ} (hk : k + 1 < n) : nx n k = k + 1 := by unfold nx; rw [if_pos hk]
theorem nx_last {n : ℕ} (hn : 1 ≤ n) : nx n (n - 1) = 0 := by unfold nx; rw [if_neg (by omega)]

include hu

theorem D_loop (O : Plane) : ∃ P : SimpleLoop (2 * h + 3), P.v = fun j : Fin (2 * h + 3) => fpt O u (vD h c l γ j.val).1 (vD h c l γ j.val).2 := by
  have hh := H.hh
  refine simpleLoop_of_nat (fun i => fpt O u (vD h c l γ i).1 (vD h c l γ i).2) (by omega) ?_ ?_
  · -- adjacency
    intro k hk
    beta_reduce
    by_cases k1 : k + 4 ≤ 2 * h + 1
    · have e1 : nx (2 * h + 3) k = k + 1 := nx_lt H (by omega)
      have e2 : nx (2 * h + 3) (k + 1) = k + 2 := nx_lt H (by omega)
      rw [e1, e2, vD_S (i := k) (by omega), vD_S (i := k + 1) (by omega), vD_S (i := k + 2) (by omega)]
      exact adjS H hu O (m0 := k + 1) (by omega) (by omega)
    · rcases (by omega : k = 2 * h - 2 ∨ k = 2 * h - 1 ∨ k = 2 * h ∨ k = 2 * h + 1 ∨ k = 2 * h + 2) with e | e | e | e | e
      · have e1 : nx (2 * h + 3) k = k + 1 := nx_lt H (by omega)
        have e2 : nx (2 * h + 3) (k + 1) = k + 2 := nx_lt H (by omega)
        rw [e1, e2, vD_S (i := k) (by omega), vD_S (i := k + 1) (by omega), vD_QK (i := k + 2) (by omega)]
        have hk2 : k + 1 + 1 = 2 * h := by omega
        have hk1 : k + 1 = 2 * h - 1 := by omega
        rw [hk2, hk1]
        exact adjSQ H hu O
      · have e1 : nx (2 * h + 3) k = k + 1 := nx_lt H (by omega)
        have e2 : nx (2 * h + 3) (k + 1) = k + 2 := nx_lt H (by omega)
        rw [e1, e2, vD_S (i := k) (by omega), vD_QK (i := k + 1) (by omega), vD_Q0 (i := k + 2) (by omega)]
        rw [show k + 1 = 2 * h by omega]
        exact adj_QK H hu O
      · have e1 : nx (2 * h + 3) k = k + 1 := nx_lt H (by omega)
        have e2 : nx (2 * h + 3) (k + 1) = k + 2 := nx_lt H (by omega)
        rw [e1, e2, vD_QK (i := k) (by omega), vD_Q0 (i := k + 1) (by omega), vD_S0 (i := k + 2) (by omega)]
        exact adj_Q0 H hu O
      · have e1 : nx (2 * h + 3) k = k + 1 := nx_lt H (by omega)
        have e2 : nx (2 * h + 3) (k + 1) = 0 := by rw [show k + 1 = 2 * h + 3 - 1 by omega]; exact nx_last H (by omega)
        rw [e1, e2, vD_Q0 (i := k) (by omega), vD_S0 (i := k + 1) (by omega), vD_S (i := 0) (by omega)]
        simpa using adj_S0 H hu O
      · have e1 : nx (2 * h + 3) k = 0 := by rw [show k = 2 * h + 3 - 1 by omega]; exact nx_last H (by omega)
        have e2 : nx (2 * h + 3) 0 = 1 := nx_lt H (by omega)
        rw [e1, e2, vD_S0 (i := k) (by omega), vD_S (i := 0) (by omega), vD_S (i := 1) (by omega)]
        simpa using adj_base_l H hu O
  · -- non-adjacent edges
    intro k l hkl hl hk2 hx
    beta_reduce
    have hk1 : k + 1 < 2 * h + 3 := by omega
    have e1 : nx (2 * h + 3) k = k + 1 := nx_lt H hk1
    by_cases hl1 : l + 1 < 2 * h + 3
    · have e2 : nx (2 * h + 3) l = l + 1 := nx_lt H hl1
      rw [e1, e2]
      by_cases a1 : l ≤ 2 * h - 2
      · rw [vD_S (i := k) (by omega), vD_S (i := k + 1) (by omega), vD_S (i := l) (by omega), vD_S (i := l + 1) (by omega)]
        exact sepSS H hu O (m := k + 1) (m' := l + 1) (by omega) (by omega) (by omega)
      · rcases (by omega : l = 2 * h - 1 ∨ l = 2 * h ∨ l = 2 * h + 1) with e | e | e
        · rw [vD_S (i := k) (by omega), vD_S (i := k + 1) (by omega), vD_S (i := l) (by omega), vD_QK (i := l + 1) (by omega)]
          rw [show l + 1 = 2 * h by omega]
          exact sepSQ H hu O (m := k + 1) (by omega) (by omega)
        · rw [vD_S (i := k) (by omega), vD_S (i := k + 1) (by omega), vD_QK (i := l) (by omega), vD_Q0 (i := l + 1) (by omega)]
          exact sepSR H hu O (m := k + 1) (by omega) (by omega)
        · by_cases a2 : k ≤ 2 * h - 2
          · rw [vD_S (i := k) (by omega), vD_S (i := k + 1) (by omega), vD_Q0 (i := l) (by omega), vD_S0 (i := l + 1) (by omega)]
            exact sepSQ0 H hu O (m := k + 1) (by omega) (by omega)
          · have hk : k = 2 * h - 1 := by omega
            rw [vD_S (i := k) (by omega), vD_QK (i := k + 1) (by omega), vD_Q0 (i := l) (by omega), vD_S0 (i := l + 1) (by omega)]
            rw [show k + 1 = 2 * h by omega]
            exact sepQQ H hu O
    · have hl2 : l = 2 * h + 2 := by omega
      have e2 : nx (2 * h + 3) l = 0 := by rw [hl2, show 2 * h + 2 = 2 * h + 3 - 1 by omega]; exact nx_last H (by omega)
      have hk0 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · exact absurd ⟨h0, by omega⟩ hx
        · exact h0
      rw [e1, e2, vD_S0 (i := l) (by omega), vD_S (i := 0) (by omega)]
      simp only [zero_add]
      have y1 := yD_pos H (i := k) hk0 (by omega)
      have y2 := yD_pos H (i := k + 1) (by omega) (by omega)
      exact (sepBase H hu O y1 y2).symm

end

end Erdos634.Draft.Wk63
