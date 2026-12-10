import Erdos634.Draft.Wk53O

/-!
# Wk53P: the labels of the successor polygon `A'` (DCG 19 Lemma 8): balance, `p != r`, and the measure `mu` drops

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 8.
Natural-index label functions: with `p r : N -> N` (the labels of `A`) the labels of `A'` are `pe k = p 0 - 1` (`k = 0`), `p k` (`0 < k < n`), `0` (`k = n`, the vertex `X`: `(0,1)`), `2` (`Z`, `Y`: `(2,1)`);
`re k = r k` (`k < n`), `1` (the three new vertices).
* `sum_pe_re`: `sum p = sum r` and `1 <= p 0` give `sum_{k < n+3} pe = sum_{k < n+3} re` (the balance of the print: both sums rise by 3).
* `mu_drop`: if `(p 0, r 0)` is undesirable and `1 <= p 0` the measure of `A'` is smaller.  `pe_ne_re`: `p k != r k` and `p 0 - 1 != r 0` give `pe k != re k`.
* `pnat`, `rnat`, `sum_pnat`, `mu_nat`: `PolyG` labels on natural indices.
-/

namespace Erdos634.Draft.Wk53

open scoped Classical

def pe (n : ℕ) (p : ℕ → ℕ) (k : ℕ) : ℕ := if k = 0 then p 0 - 1 else if k < n then p k else if k = n then 0 else 2
def re (n : ℕ) (r : ℕ → ℕ) (k : ℕ) : ℕ := if k < n then r k else 1

theorem sum_pe_re (n : ℕ) (hn : 1 ≤ n) (p r : ℕ → ℕ) (hp0 : 1 ≤ p 0) (hbal : ∑ k ∈ Finset.range n, p k = ∑ k ∈ Finset.range n, r k) :
    ∑ k ∈ Finset.range (n + 3), pe n p k = ∑ k ∈ Finset.range (n + 3), re n r k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hP : ∑ k ∈ Finset.range (m + 1 + 3), pe (m + 1) p k = ∑ i ∈ Finset.range m, p (i + 1) + (p 0 - 1) + 4 := by
    rw [show m + 1 + 3 = m + 1 + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ']
    have e1 : ∑ i ∈ Finset.range m, pe (m + 1) p (i + 1) = ∑ i ∈ Finset.range m, p (i + 1) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have := Finset.mem_range.mp hi
      unfold pe; rw [if_neg (by omega), if_pos (by omega)]
    rw [e1]
    have e0 : pe (m + 1) p 0 = p 0 - 1 := by unfold pe; simp
    have e2 : pe (m + 1) p (m + 1) = 0 := by unfold pe; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    have e3 : pe (m + 1) p (m + 1 + 1) = 2 := by unfold pe; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have e4 : pe (m + 1) p (m + 1 + 1 + 1) = 2 := by unfold pe; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [e0, e2, e3, e4]
  have hR : ∑ k ∈ Finset.range (m + 1 + 3), re (m + 1) r k = ∑ k ∈ Finset.range (m + 1), r k + 3 := by
    rw [show m + 1 + 3 = m + 1 + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have e1 : ∑ k ∈ Finset.range (m + 1), re (m + 1) r k = ∑ k ∈ Finset.range (m + 1), r k := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have := Finset.mem_range.mp hi
      unfold re; rw [if_pos this]
    have e2 : re (m + 1) r (m + 1) = 1 := by unfold re; rw [if_neg (by omega)]
    have e3 : re (m + 1) r (m + 1 + 1) = 1 := by unfold re; rw [if_neg (by omega)]
    have e4 : re (m + 1) r (m + 1 + 1 + 1) = 1 := by unfold re; rw [if_neg (by omega)]
    rw [e1, e2, e3, e4]
  rw [hP, hR, ← hbal, Finset.sum_range_succ']
  omega

theorem pe_ne_re (n : ℕ) (p r : ℕ → ℕ) (hne : ∀ k, k < n → p k ≠ r k) (h0 : p 0 - 1 ≠ r 0) (hn : 1 ≤ n) {k : ℕ} (hk : k < n + 3) :
    pe n p k ≠ re n r k := by
  unfold pe re
  by_cases hk0 : k = 0
  · subst hk0; simpa [show 0 < n by omega] using h0
  · by_cases hkn : k < n
    · rw [if_neg hk0, if_pos hkn, if_pos hkn]; exact hne k hkn
    · rw [if_neg hk0, if_neg hkn, if_neg hkn]
      by_cases hk' : k = n <;> simp [hk']

theorem Des_new : Des 0 1 ∧ Des 2 1 := by unfold Des; decide

theorem mu_drop (n : ℕ) (hn : 1 ≤ n) (p r : ℕ → ℕ) (hp0 : 1 ≤ p 0) (hd : ¬ Des (p 0) (r 0)) :
    ∑ k ∈ Finset.range (n + 3), (if Des (pe n p k) (re n r k) then 0 else pe n p k + re n r k) <
      ∑ k ∈ Finset.range n, (if Des (p k) (r k) then 0 else p k + r k) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have e2 : (if Des (pe n p n) (re n r n) then 0 else pe n p n + re n r n) = 0 := by
    have : pe n p n = 0 := by unfold pe; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    have h2 : re n r n = 1 := by unfold re; rw [if_neg (by omega)]
    rw [this, h2, if_pos Des_new.1]
  have e3 : (if Des (pe n p (n + 1)) (re n r (n + 1)) then 0 else pe n p (n + 1) + re n r (n + 1)) = 0 := by
    have : pe n p (n + 1) = 2 := by unfold pe; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have h2 : re n r (n + 1) = 1 := by unfold re; rw [if_neg (by omega)]
    rw [this, h2, if_pos Des_new.2]
  have e4 : (if Des (pe n p (n + 2)) (re n r (n + 2)) then 0 else pe n p (n + 2) + re n r (n + 2)) = 0 := by
    have : pe n p (n + 2) = 2 := by unfold pe; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have h2 : re n r (n + 2) = 1 := by unfold re; rw [if_neg (by omega)]
    rw [this, h2, if_pos Des_new.2]
  rw [e4, e3, e2, add_zero, add_zero, add_zero]
  apply Finset.sum_lt_sum
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    by_cases hk0 : k = 0
    · subst hk0
      have e0 : pe n p 0 = p 0 - 1 := by unfold pe; simp
      have e1 : re n r 0 = r 0 := by unfold re; rw [if_pos (by omega)]
      rw [e0, e1, if_neg hd]
      split_ifs <;> omega
    · have e0 : pe n p k = p k := by unfold pe; rw [if_neg hk0, if_pos hk']
      have e1 : re n r k = r k := by unfold re; rw [if_pos hk']
      rw [e0, e1]
  · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    have e0 : pe n p 0 = p 0 - 1 := by unfold pe; simp
    have e1 : re n r 0 = r 0 := by unfold re; rw [if_pos (by omega)]
    rw [e0, e1, if_neg hd]
    split_ifs <;> omega

/-! ### labels of a `PolyG` on natural indices -/

noncomputable def pnat {γ δ : ℝ} (A : PolyG γ δ) (k : ℕ) : ℕ := if h : k < A.N then A.p ⟨k, h⟩ else 0
noncomputable def rnat {γ δ : ℝ} (A : PolyG γ δ) (k : ℕ) : ℕ := if h : k < A.N then A.r ⟨k, h⟩ else 0

theorem pnat_lt {γ δ : ℝ} (A : PolyG γ δ) {k : ℕ} (hk : k < A.N) : pnat A k = A.p ⟨k, hk⟩ := by unfold pnat; rw [dif_pos hk]
theorem rnat_lt {γ δ : ℝ} (A : PolyG γ δ) {k : ℕ} (hk : k < A.N) : rnat A k = A.r ⟨k, hk⟩ := by unfold rnat; rw [dif_pos hk]

theorem sum_pnat {γ δ : ℝ} (A : PolyG γ δ) : ∑ k ∈ Finset.range A.N, pnat A k = ∑ j : Fin A.N, A.p j := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => pnat A k) A.N]
  exact Finset.sum_congr rfl (fun j _ => by rw [pnat_lt A j.isLt])

theorem sum_rnat {γ δ : ℝ} (A : PolyG γ δ) : ∑ k ∈ Finset.range A.N, rnat A k = ∑ j : Fin A.N, A.r j := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => rnat A k) A.N]
  exact Finset.sum_congr rfl (fun j _ => by rw [rnat_lt A j.isLt])

theorem mu_nat {γ δ : ℝ} (A : PolyG γ δ) :
    A.mu = ∑ k ∈ Finset.range A.N, (if Des (pnat A k) (rnat A k) then 0 else pnat A k + rnat A k) := by
  unfold PolyG.mu
  rw [← Fin.sum_univ_eq_sum_range (fun k => if Des (pnat A k) (rnat A k) then 0 else pnat A k + rnat A k) A.N]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [pnat_lt A j.isLt, rnat_lt A j.isLt]

end Erdos634.Draft.Wk53
