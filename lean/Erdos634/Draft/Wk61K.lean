import Erdos634.Draft.Wk61J
import Erdos634.Draft.Wk53F

/-!
# Wk61K: DCG 19 Theorem 3, Case I surgery: the simple loop `v_0, ..., v_{n-1}, w_0, ..., w_{M+1}` (atom T3-3a)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case I (the polygon `A'`).
Generalizes `Wk53F.simpleLoop_ext` (three new vertices) to `M + 2` new vertices `w_0, ..., w_{M+1}` inserted on the side `[v_{n-1}, v_0]`.
`extVL P W k` is `v_k` for `k < n` and `w_{k-n}` afterwards.  The hypotheses are packaged, not enumerated per edge:
the first piece `Sa = [v_{n-1}, w_0]` and the last piece `Sb = [w_{M+1}, v_0]` lie in the old side, miss `v_0`, respectively `v_{n-1}`, and are disjoint;
the chain edges `[w_j, w_{j+1}]` (`j <= M`) form a simple path and meet `Sa`, `Sb` only in `w_0`, `w_{M+1}`; and every old edge `[v_k, v_{k+1}]`, `k + 2 <= n`, is disjoint from every chain edge.
Conclusion `simpleLoop_extL`: `exists P' : SimpleLoop (n + M + 2)` with vertices `extVL P W`.
-/

namespace Erdos634.Draft.Wk61

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk53
open Erdos634.Draft.Wk52 (nx simpleLoop_of_nat fin_cast_val)

/-- the vertex function of `v_0, ..., v_{n-1}, w_0, ..., w_{L-1}` on natural indices -/
noncomputable def extVL {n : ℕ} [NeZero n] (P : SimpleLoop n) (W : ℕ → Plane) (k : ℕ) : Plane :=
  if k < n then vNP P k else W (k - n)

theorem inter_single_of_sub {A A' B : Set Plane} {p : Plane} (h : A ∩ B = {p}) (hsub : A' ⊆ A) (hp : p ∈ A') (hpB : p ∈ B) :
    A' ∩ B = {p} := by
  apply Set.Subset.antisymm
  · rintro z ⟨h1, h2⟩
    have : z ∈ A ∩ B := ⟨hsub h1, h2⟩
    rwa [h] at this
  · intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hp, hpB⟩

theorem disj_of_inter_single {A A' B : Set Plane} {p : Plane} (h : A ∩ B = {p}) (hsub : A' ⊆ A) (hp : p ∉ A') :
    Disjoint A' B := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  have : z ∈ A ∩ B := ⟨hsub hz1, hz2⟩
  rw [h, Set.mem_singleton_iff] at this
  exact hp (this ▸ hz1)

section
variable {n : ℕ} [NeZero n] (P : SimpleLoop n) (W : ℕ → Plane)

theorem extL_lt {k : ℕ} (hk : k < n) : extVL P W k = vNP P k := by unfold extVL; rw [if_pos hk]

theorem extL_chain (j : ℕ) : extVL P W (n + j) = W j := by
  unfold extVL; rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem nxL_lt {N k : ℕ} (hk : k + 1 < N) : nx N k = k + 1 := by unfold nx; rw [if_pos hk]
theorem nxL_last {N : ℕ} (hN : 1 ≤ N) : nx N (N - 1) = 0 := by unfold nx; rw [if_neg (by omega)]

theorem simpleLoop_extL (hn3 : 3 ≤ n) {M : ℕ}
    (hSa : segment ℝ (vNP P (n - 1)) (W 0) ⊆ segment ℝ (vNP P (n - 1)) (vNP P n))
    (hSb : segment ℝ (W (M + 1)) (vNP P n) ⊆ segment ℝ (vNP P (n - 1)) (vNP P n))
    (hva : vNP P n ∉ segment ℝ (vNP P (n - 1)) (W 0))
    (hvb : vNP P (n - 1) ∉ segment ℝ (W (M + 1)) (vNP P n))
    (hab : Disjoint (segment ℝ (vNP P (n - 1)) (W 0)) (segment ℝ (W (M + 1)) (vNP P n)))
    (hch_adj : ∀ j, j + 1 ≤ M → segment ℝ (W j) (W (j + 1)) ∩ segment ℝ (W (j + 1)) (W (j + 2)) = {W (j + 1)})
    (hch_non : ∀ i j, i + 2 ≤ j → j ≤ M → Disjoint (segment ℝ (W i) (W (i + 1))) (segment ℝ (W j) (W (j + 1))))
    (ha0 : segment ℝ (vNP P (n - 1)) (W 0) ∩ segment ℝ (W 0) (W 1) = {W 0})
    (ha_ch : ∀ j, 1 ≤ j → j ≤ M → Disjoint (segment ℝ (vNP P (n - 1)) (W 0)) (segment ℝ (W j) (W (j + 1))))
    (hbM : segment ℝ (W M) (W (M + 1)) ∩ segment ℝ (W (M + 1)) (vNP P n) = {W (M + 1)})
    (hb_ch : ∀ j, j + 1 ≤ M → Disjoint (segment ℝ (W j) (W (j + 1))) (segment ℝ (W (M + 1)) (vNP P n)))
    (hold_ch : ∀ k, k + 2 ≤ n → ∀ j, j ≤ M →
      Disjoint (segment ℝ (vNP P k) (vNP P (k + 1))) (segment ℝ (W j) (W (j + 1)))) :
    ∃ P' : SimpleLoop (n + M + 2), P'.v = fun j : Fin (n + M + 2) => extVL P W j.val := by
  have hnn : n - 1 + 1 = n := by omega
  have hlast : segment ℝ (vNP P (n - 1)) (vNP P n) ∩ segment ℝ (vNP P n) (vNP P (n + 1)) = {vNP P n} := by
    have := adjP P (n - 1)
    rwa [hnn, show n - 1 + 2 = n + 1 by omega] at this
  have hlast2 : segment ℝ (vNP P (n - 2)) (vNP P (n - 1)) ∩ segment ℝ (vNP P (n - 1)) (vNP P n) = {vNP P (n - 1)} := by
    have := adjP P (n - 2)
    rwa [show n - 2 + 1 = n - 1 by omega, show n - 2 + 2 = n by omega] at this
  have vold : ∀ k, k < n → extVL P W k = vNP P k := fun k hk => extL_lt P W hk
  have vn : extVL P W n = W 0 := extL_chain P W 0
  have hN0 : nx (n + M + 2) (n + M + 1) = 0 := by
    have := nxL_last (N := n + M + 2) (by omega)
    rwa [show n + M + 2 - 1 = n + M + 1 by omega] at this
  refine simpleLoop_of_nat (extVL P W) (by omega) ?_ ?_
  · -- adjacency
    intro k hk
    rcases (by omega : k + 3 ≤ n ∨ k + 2 = n ∨ k + 1 = n ∨ (n ≤ k ∧ k + 1 ≤ n + M) ∨ k = n + M ∨ k = n + M + 1) with
      h | h | h | h | h | h
    · have := adjP P k
      rw [nxL_lt (N := n + M + 2) (k := k) (by omega), nxL_lt (N := n + M + 2) (k := k + 1) (by omega),
        vold k (by omega), vold (k + 1) (by omega), vold (k + 1 + 1) (by omega)]
      exact this
    · obtain rfl : k = n - 2 := by omega
      have n1 : nx (n + M + 2) (n - 2) = n - 1 := by rw [nxL_lt (by omega)]; omega
      have n2 : nx (n + M + 2) (n - 1) = n := by rw [nxL_lt (by omega), hnn]
      rw [n1, n2, vold (n - 2) (by omega), vold (n - 1) (by omega), vn]
      rw [Set.inter_comm] at hlast2 ⊢
      exact inter_single_of_sub hlast2 hSa (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    · obtain rfl : k = n - 1 := by omega
      have n1 : nx (n + M + 2) (n - 1) = n := by rw [nxL_lt (by omega), hnn]
      have n2 : nx (n + M + 2) n = n + 1 := nxL_lt (by omega)
      have v1 : extVL P W (n + 1) = W 1 := extL_chain P W 1
      rw [n1, n2, vold (n - 1) (by omega), vn, v1]
      exact ha0
    · obtain ⟨j, rfl⟩ : ∃ j, k = n + j := ⟨k - n, by omega⟩
      have n1 : nx (n + M + 2) (n + j) = n + j + 1 := nxL_lt (by omega)
      have n2 : nx (n + M + 2) (n + j + 1) = n + j + 2 := nxL_lt (by omega)
      have c0 : extVL P W (n + j) = W j := extL_chain P W j
      have c1 : extVL P W (n + j + 1) = W (j + 1) := extL_chain P W (j + 1)
      have c2 : extVL P W (n + j + 2) = W (j + 2) := extL_chain P W (j + 2)
      rw [n1, n2, c0, c1, c2]
      exact hch_adj j (by omega)
    · obtain rfl : k = n + M := by omega
      have n1 : nx (n + M + 2) (n + M) = n + M + 1 := nxL_lt (by omega)
      have n2 : nx (n + M + 2) (n + M + 1) = 0 := hN0
      have c0 : extVL P W (n + M) = W M := extL_chain P W M
      have c1 : extVL P W (n + M + 1) = W (M + 1) := extL_chain P W (M + 1)
      rw [n1, n2, c0, c1, vold 0 (by omega), ← vNP_n0 P]
      exact hbM
    · obtain rfl : k = n + M + 1 := by omega
      have n2 : nx (n + M + 2) 0 = 1 := nxL_lt (by omega)
      have c1 : extVL P W (n + M + 1) = W (M + 1) := extL_chain P W (M + 1)
      rw [hN0, n2, c1, vold 0 (by omega), vold 1 (by omega), ← vNP_n0 P, ← vNP_n1 P]
      exact inter_single_of_sub hlast hSb (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
  · -- non-adjacency
    intro k l hkl hl hk2 hx
    have eo : ∀ k, k + 2 ≤ n →
        segment ℝ (extVL P W k) (extVL P W (nx (n + M + 2) k)) = segment ℝ (vNP P k) (vNP P (k + 1)) := by
      intro k hk
      rw [nxL_lt (by omega), vold k (by omega), vold (k + 1) (by omega)]
    have ea : segment ℝ (extVL P W (n - 1)) (extVL P W (nx (n + M + 2) (n - 1))) = segment ℝ (vNP P (n - 1)) (W 0) := by
      rw [nxL_lt (by omega), hnn, vold (n - 1) (by omega), vn]
    have ec : ∀ j, j ≤ M → segment ℝ (extVL P W (n + j)) (extVL P W (nx (n + M + 2) (n + j))) =
        segment ℝ (W j) (W (j + 1)) := by
      intro j hj
      have c1 : extVL P W (n + j + 1) = W (j + 1) := extL_chain P W (j + 1)
      rw [nxL_lt (by omega), c1, extL_chain P W j]
    have ed : segment ℝ (extVL P W (n + M + 1)) (extVL P W (nx (n + M + 2) (n + M + 1))) =
        segment ℝ (W (M + 1)) (vNP P n) := by
      have c1 : extVL P W (n + M + 1) = W (M + 1) := extL_chain P W (M + 1)
      rw [hN0, c1, vold 0 (by omega), ← vNP_n0 P]
    have hsideN : ∀ i, 1 ≤ i → i + 2 ≤ n - 1 →
        Disjoint (segment ℝ (vNP P i) (vNP P (i + 1))) (segment ℝ (vNP P (n - 1)) (vNP P n)) := by
      intro i hi1 hi2
      have := nonadjP P (i := i) (j := n - 1) (by omega) hi2 (by omega)
      rwa [hnn] at this
    rcases (by omega : l + 2 ≤ n ∨ l + 1 = n ∨ (n ≤ l ∧ l ≤ n + M) ∨ l = n + M + 1) with hl1 | hl1 | hl1 | hl1
    · rw [eo k (by omega), eo l hl1]
      exact nonadjP P (by omega) hk2 (by omega)
    · obtain rfl : l = n - 1 := by omega
      rw [ea, eo k (by omega)]
      by_cases hk0 : k = 0
      · subst hk0
        have h0 : segment ℝ (vNP P 0) (vNP P (0 + 1)) = segment ℝ (vNP P n) (vNP P (n + 1)) := by
          rw [vNP_n0 P, show n + 1 = n + 1 from rfl, vNP_n1 P]
        rw [h0]
        exact (disj_of_inter_single hlast hSa hva).symm
      · exact (hsideN k (by omega) (by omega)).mono_right hSa
    · obtain ⟨j, rfl⟩ : ∃ j, l = n + j := ⟨l - n, by omega⟩
      rw [ec j (by omega)]
      rcases (by omega : k + 2 ≤ n ∨ k + 1 = n ∨ (n ≤ k)) with hk1 | hk1 | hk1
      · rw [eo k hk1]
        exact hold_ch k hk1 j (by omega)
      · obtain rfl : k = n - 1 := by omega
        rw [ea]
        exact ha_ch j (by omega) (by omega)
      · obtain ⟨i, rfl⟩ : ∃ i, k = n + i := ⟨k - n, by omega⟩
        rw [ec i (by omega)]
        exact hch_non i j (by omega) (by omega)
    · obtain rfl : l = n + M + 1 := by omega
      rw [ed]
      have hk0 : k ≠ 0 := fun h0 => hx ⟨h0, by omega⟩
      rcases (by omega : k + 2 ≤ n ∨ k + 1 = n ∨ (n ≤ k)) with hk1 | hk1 | hk1
      · rw [eo k hk1]
        by_cases hk2' : k + 2 = n
        · obtain rfl : k = n - 2 := by omega
          have hh : segment ℝ (vNP P (n - 2)) (vNP P (n - 2 + 1)) = segment ℝ (vNP P (n - 2)) (vNP P (n - 1)) := by
            rw [show n - 2 + 1 = n - 1 by omega]
          rw [hh]
          rw [Set.inter_comm] at hlast2
          exact (disj_of_inter_single hlast2 hSb hvb).symm
        · exact (hsideN k (by omega) (by omega)).mono_right hSb
      · obtain rfl : k = n - 1 := by omega
        rw [ea]
        exact hab
      · obtain ⟨i, rfl⟩ : ∃ i, k = n + i := ⟨k - n, by omega⟩
        rw [ec i (by omega)]
        exact hb_ch i (by omega)

end

end Erdos634.Draft.Wk61
