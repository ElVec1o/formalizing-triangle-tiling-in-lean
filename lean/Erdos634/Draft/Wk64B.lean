import Erdos634.Draft.Wk64A
import Erdos634.Draft.Wk52A

/-!
# Wk64B: the telescoping identity of the spiral polygon `D` and its `k` trapezoids (a combinatorial lemma, no geometry)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case II.
`vDg S Q K i` is the vertex list of `D` (`S_{i+1}` for `i + 2 <= K`, `Q_K`, `Q_0`, `S_0`; `K + 2` vertices), `S m` the free top corner `R_m` and `Q m` the end `E_m` of the long base of the trapezoid `T_{m+1}`
(whose vertices are `O, Q m, S m, Q (m+1)`).  For any step function `Phi` with
* `Phi O (Q m) + Phi (Q m) O = 0` (`1 <= m <= K-1`: the interior edges cancel),
* `Phi (S m) (Q (m+1)) + Phi (Q (m+1)) (S (m+1)) = Phi (S m) (S (m+1))` (`Q (m+1)` splits the side `[S m, S (m+1)]`),
* `Phi (Q K) O + Phi O (Q 0) = Phi (Q K) (Q 0)` (`O, Q K, Q 0` collinear),
`tele`: the sum of `Phi` over the edges of `D` equals the sum over the `K` trapezoids of the four edge terms (`K = N + 2`).  Used with `Phi = SP z` (winding) and `Phi = cc` (shoelace).
-/

namespace Erdos634.Draft.Wk64

open Erdos634.Draft.Wk52 (nx)

def vDg {X : Type*} (S Q : ℕ → X) (K i : ℕ) : X :=
  if i + 2 ≤ K then S (i + 1) else if i + 1 = K then Q K else if i = K then Q 0 else S 0

section
variable {X : Type*} {S Q : ℕ → X} {K i : ℕ}

theorem vDg_S (h : i + 2 ≤ K) : vDg S Q K i = S (i + 1) := by unfold vDg; rw [if_pos h]
theorem vDg_QK (h : i + 1 = K) : vDg S Q K i = Q K := by unfold vDg; rw [if_neg (by omega), if_pos h]
theorem vDg_Q0 (h : i = K) : vDg S Q K i = Q 0 := by unfold vDg; rw [if_neg (by omega), if_neg (by omega), if_pos h]
theorem vDg_S0 (h : K + 1 ≤ i) : vDg S Q K i = S 0 := by
  unfold vDg; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
end

theorem nx_lt' {n k : ℕ} (hk : k + 1 < n) : nx n k = k + 1 := by unfold nx; rw [if_pos hk]
theorem nx_last' {n k : ℕ} (hk : k + 1 = n) : nx n k = 0 := by unfold nx; rw [if_neg (by omega)]

theorem sum_range_four (t : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range (N + 4), t i = ∑ i ∈ Finset.range N, t i + t N + t (N + 1) + t (N + 2) + t (N + 3) := by
  simp only [Finset.sum_range_succ, ← add_assoc]

theorem tele {X : Type*} (Φ : X → X → ℝ) (N : ℕ) (S Q : ℕ → X) (O : X)
    (hAn : ∀ m, 1 ≤ m → m < N + 2 → Φ O (Q m) + Φ (Q m) O = 0)
    (hSp : ∀ m, m ≤ N → Φ (S m) (Q (m + 1)) + Φ (Q (m + 1)) (S (m + 1)) = Φ (S m) (S (m + 1)))
    (hQ : Φ (Q (N + 2)) O + Φ O (Q 0) = Φ (Q (N + 2)) (Q 0)) :
    ∑ i ∈ Finset.range (N + 4), Φ (vDg S Q (N + 2) i) (vDg S Q (N + 2) (nx (N + 4) i)) =
      ∑ m ∈ Finset.range (N + 2), (Φ O (Q m) + Φ (Q m) (S m) + Φ (S m) (Q (m + 1)) + Φ (Q (m + 1)) O) := by
  have e1 : ∀ i, i < N → Φ (vDg S Q (N + 2) i) (vDg S Q (N + 2) (nx (N + 4) i)) = Φ (S (i + 1)) (S (i + 2)) := by
    intro i hi
    rw [nx_lt' (by omega), vDg_S (by omega), vDg_S (i := i + 1) (by omega)]
  have e2 : Φ (vDg S Q (N + 2) N) (vDg S Q (N + 2) (nx (N + 4) N)) = Φ (S (N + 1)) (Q (N + 2)) := by
    rw [nx_lt' (by omega), vDg_S (by omega), vDg_QK (i := N + 1) (by omega)]
  have e3 : Φ (vDg S Q (N + 2) (N + 1)) (vDg S Q (N + 2) (nx (N + 4) (N + 1))) = Φ (Q (N + 2)) (Q 0) := by
    rw [nx_lt' (by omega), vDg_QK (i := N + 1) (by omega), vDg_Q0 (i := N + 1 + 1) (by omega)]
  have e4 : Φ (vDg S Q (N + 2) (N + 2)) (vDg S Q (N + 2) (nx (N + 4) (N + 2))) = Φ (Q 0) (S 0) := by
    rw [nx_lt' (by omega), vDg_Q0 (i := N + 2) (by omega), vDg_S0 (i := N + 2 + 1) (by omega)]
  have e5 : Φ (vDg S Q (N + 2) (N + 3)) (vDg S Q (N + 2) (nx (N + 4) (N + 3))) = Φ (S 0) (S 1) := by
    rw [nx_last' (by omega), vDg_S0 (i := N + 3) (by omega), vDg_S (i := 0) (by omega)]
  rw [sum_range_four, e2, e3, e4, e5, Finset.sum_congr rfl (fun i hi => e1 i (Finset.mem_range.mp hi))]
  -- the S-S terms split
  have h1 : ∑ i ∈ Finset.range N, Φ (S (i + 1)) (S (i + 2)) =
      ∑ i ∈ Finset.range N, (Φ (S (i + 1)) (Q (i + 2)) + Φ (Q (i + 2)) (S (i + 2))) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have := hSp (i + 1) (by have := Finset.mem_range.mp hi; omega)
    exact this.symm
  have h0 := hSp 0 (by omega)
  -- the right side
  simp only [Finset.sum_add_distrib]
  have rA : ∑ m ∈ Finset.range (N + 2), Φ O (Q m) = ∑ m ∈ Finset.range (N + 1), Φ O (Q (m + 1)) + Φ O (Q 0) :=
    Finset.sum_range_succ' (fun m => Φ O (Q m)) (N + 1)
  have rE : ∑ m ∈ Finset.range (N + 2), Φ (Q (m + 1)) O = ∑ m ∈ Finset.range (N + 1), Φ (Q (m + 1)) O + Φ (Q (N + 2)) O :=
    Finset.sum_range_succ (fun m => Φ (Q (m + 1)) O) (N + 1)
  have rAE : ∑ m ∈ Finset.range (N + 1), Φ O (Q (m + 1)) + ∑ m ∈ Finset.range (N + 1), Φ (Q (m + 1)) O = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero (fun m hm => hAn (m + 1) (by omega) (by have := Finset.mem_range.mp hm; omega))
  have rB : ∑ m ∈ Finset.range (N + 2), Φ (Q m) (S m) =
      ∑ m ∈ Finset.range N, Φ (Q (m + 2)) (S (m + 2)) + Φ (Q 1) (S 1) + Φ (Q 0) (S 0) := by
    rw [Finset.sum_range_succ' (fun m => Φ (Q m) (S m)) (N + 1), Finset.sum_range_succ' (fun m => Φ (Q (m + 1)) (S (m + 1))) N]
  have rC : ∑ m ∈ Finset.range (N + 2), Φ (S m) (Q (m + 1)) =
      ∑ m ∈ Finset.range N, Φ (S (m + 1)) (Q (m + 2)) + Φ (S 0) (Q 1) + Φ (S (N + 1)) (Q (N + 2)) := by
    rw [Finset.sum_range_succ (fun m => Φ (S m) (Q (m + 1))) (N + 1), Finset.sum_range_succ' (fun m => Φ (S m) (Q (m + 1))) N]
  rw [h1, Finset.sum_add_distrib]
  linarith

end Erdos634.Draft.Wk64
