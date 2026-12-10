import Erdos634.Draft.Wk53E

/-!
# Wk53F: natural-index vertex data of a `SimpleLoop` and the simplicity of the extended loop `v_0 .. v_{n-1}, X, Z, Y` (DCG 19 Lemma 8, Fin bookkeeping)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 8.
No geometry here.  `vNP P i = P.v (i : Fin n)` (cyclic), `nonadjP`, `adjP` restate `SimpleLoop.nonadj/adj` in natural indices.  `extV P X Z Y` is the vertex function of the loop
`v_0, ..., v_{n-1}, X, Z, Y` (the print's `A'`: the side `V_{n-1} V_0` is replaced by `V_{n-1} X Z Y V_0`).
`simpleLoop_ext`: if `X` lies on the side `[v_{n-1}, v_0]` (not at `v_0`) and the new edges `[v_{n-1},X]`, `[X,Z]`, `[Z,Y]`, `[Y,v_0]` meet each other and the old edges as listed
(adjacent ones in the common point only, the others not at all), the extended loop is a `SimpleLoop (n+3)`.
-/

namespace Erdos634.Draft.Wk53

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E
open Erdos634.Draft.Wk52 (nx simpleLoop_of_nat fin_cast_val)

noncomputable def vNP {n : ℕ} [NeZero n] (P : SimpleLoop n) (i : ℕ) : Plane := P.v (i : Fin n)

theorem vNP_succ {n : ℕ} [NeZero n] (P : SimpleLoop n) (i : ℕ) : vNP P (i + 1) = P.v ((i : Fin n) + 1) := by
  unfold vNP; rw [Nat.cast_add_one]

theorem vNP_mod {n : ℕ} [NeZero n] (P : SimpleLoop n) (i : ℕ) : vNP P (i + n) = vNP P i := by
  unfold vNP; rw [Nat.cast_add, Fin.natCast_self, add_zero]

theorem vNP_n0 {n : ℕ} [NeZero n] (P : SimpleLoop n) : vNP P n = vNP P 0 := by
  have := vNP_mod P 0; rwa [zero_add] at this

theorem vNP_n1 {n : ℕ} [NeZero n] (P : SimpleLoop n) : vNP P (n + 1) = vNP P 1 := by
  have := vNP_mod P 1; rwa [add_comm] at this

theorem vNP_lt {n : ℕ} [NeZero n] (P : SimpleLoop n) {i : ℕ} (hi : i < n) : vNP P i = P.v ⟨i, hi⟩ := by
  unfold vNP; congr 1; ext; exact fin_cast_val hi

theorem nonadjP {n : ℕ} [NeZero n] (P : SimpleLoop n) {i j : ℕ} (hj : j < n) (hij : i + 2 ≤ j) (hx : ¬ (i = 0 ∧ j = n - 1)) :
    Disjoint (segment ℝ (vNP P i) (vNP P (i + 1))) (segment ℝ (vNP P j) (vNP P (j + 1))) := by
  have hi : i < n := by omega
  have hi1 : i + 1 < n := by omega
  have := P.nonadj (i : Fin n) (j : Fin n) ?_ ?_ ?_
  · rw [vNP_succ P i, vNP_succ P j]; exact this
  · intro h
    have := congrArg Fin.val h
    rw [fin_cast_val hj, fin_cast_val hi] at this
    omega
  · intro h
    have h' : ((j : ℕ) : Fin n) = ((i + 1 : ℕ) : Fin n) := by rw [Nat.cast_add_one]; exact h
    have := congrArg Fin.val h'
    rw [fin_cast_val hj, fin_cast_val hi1] at this
    omega
  · intro h
    have h' : ((j + 1 : ℕ) : Fin n) = ((i : ℕ) : Fin n) := by rw [Nat.cast_add_one]; exact h
    have hm := congrArg Fin.val h'
    rw [Fin.val_natCast, fin_cast_val hi] at hm
    by_cases hc : j + 1 < n
    · rw [Nat.mod_eq_of_lt hc] at hm; omega
    · have hjN : j + 1 = n := by omega
      rw [hjN, Nat.mod_self] at hm
      exact hx ⟨hm.symm, by omega⟩

theorem adjP {n : ℕ} [NeZero n] (P : SimpleLoop n) (i : ℕ) :
    segment ℝ (vNP P i) (vNP P (i + 1)) ∩ segment ℝ (vNP P (i + 1)) (vNP P (i + 2)) = {vNP P (i + 1)} := by
  have := P.adj (i : Fin n)
  have e2 : vNP P (i + 2) = P.v ((i : Fin n) + 2) := by
    show vNP P ((i + 1) + 1) = _
    rw [vNP_succ P (i + 1), Nat.cast_add_one, add_assoc, one_add_one_eq_two]
  rw [vNP_succ P i, e2]
  exact this

/-- the vertex function of `v_0, ..., v_{n-1}, X, Z, Y` on natural indices -/
noncomputable def extV {n : ℕ} [NeZero n] (P : SimpleLoop n) (X Z Y : Plane) (k : ℕ) : Plane :=
  if k < n then vNP P k else if k = n then X else if k = n + 1 then Z else Y

theorem nx_lt3 {n k : ℕ} (hk : k + 1 < n + 3) : nx (n + 3) k = k + 1 := by unfold nx; rw [if_pos hk]
theorem nx_last3 {n : ℕ} : nx (n + 3) (n + 2) = 0 := by unfold nx; rw [if_neg (by omega)]

section
variable {n : ℕ} [NeZero n] (P : SimpleLoop n) (X Z Y : Plane)

theorem ext_lt {k : ℕ} (hk : k < n) : extV P X Z Y k = vNP P k := by unfold extV; rw [if_pos hk]
theorem ext_n : extV P X Z Y n = X := by unfold extV; simp
theorem ext_n1 : extV P X Z Y (n + 1) = Z := by unfold extV; simp
theorem ext_n2 : extV P X Z Y (n + 2) = Y := by unfold extV; simp

theorem simpleLoop_ext (hn3 : 3 ≤ n)
    (hXs : segment ℝ (vNP P (n - 1)) X ⊆ segment ℝ (vNP P (n - 1)) (vNP P n))
    (hXv : vNP P n ∉ segment ℝ (vNP P (n - 1)) X)
    (hab : segment ℝ (vNP P (n - 1)) X ∩ segment ℝ X Z = {X})
    (hbc : segment ℝ X Z ∩ segment ℝ Z Y = {Z})
    (hcd : segment ℝ Z Y ∩ segment ℝ Y (vNP P n) = {Y})
    (hd0 : segment ℝ Y (vNP P n) ∩ segment ℝ (vNP P n) (vNP P (n + 1)) = {vNP P n})
    (hac : Disjoint (segment ℝ (vNP P (n - 1)) X) (segment ℝ Z Y))
    (had : Disjoint (segment ℝ (vNP P (n - 1)) X) (segment ℝ Y (vNP P n)))
    (hbd : Disjoint (segment ℝ X Z) (segment ℝ Y (vNP P n)))
    (hb0 : Disjoint (segment ℝ (vNP P 0) (vNP P 1)) (segment ℝ X Z))
    (hc0 : Disjoint (segment ℝ (vNP P 0) (vNP P 1)) (segment ℝ Z Y))
    (hfb : ∀ k, 1 ≤ k → k + 2 ≤ n → Disjoint (segment ℝ (vNP P k) (vNP P (k + 1))) (segment ℝ X Z))
    (hfc : ∀ k, 1 ≤ k → k + 2 ≤ n → Disjoint (segment ℝ (vNP P k) (vNP P (k + 1))) (segment ℝ Z Y))
    (hfd : ∀ k, 1 ≤ k → k + 2 ≤ n → Disjoint (segment ℝ (vNP P k) (vNP P (k + 1))) (segment ℝ Y (vNP P n))) :
    ∃ P' : SimpleLoop (n + 3), P'.v = fun j : Fin (n + 3) => extV P X Z Y j.val := by
  have hnn : n - 1 + 1 = n := by omega
  have eo : ∀ k, k + 2 ≤ n → segment ℝ (extV P X Z Y k) (extV P X Z Y (nx (n + 3) k)) = segment ℝ (vNP P k) (vNP P (k + 1)) := by
    intro k hk
    rw [nx_lt3 (by omega), ext_lt P X Z Y (by omega), ext_lt P X Z Y (by omega)]
  have ea : segment ℝ (extV P X Z Y (n - 1)) (extV P X Z Y (nx (n + 3) (n - 1))) = segment ℝ (vNP P (n - 1)) X := by
    rw [nx_lt3 (by omega), hnn, ext_lt P X Z Y (by omega), ext_n]
  have eb : segment ℝ (extV P X Z Y n) (extV P X Z Y (nx (n + 3) n)) = segment ℝ X Z := by
    rw [nx_lt3 (by omega), ext_n, ext_n1]
  have ec : segment ℝ (extV P X Z Y (n + 1)) (extV P X Z Y (nx (n + 3) (n + 1))) = segment ℝ Z Y := by
    rw [nx_lt3 (by omega), ext_n1, ext_n2]
  have ed : segment ℝ (extV P X Z Y (n + 2)) (extV P X Z Y (nx (n + 3) (n + 2))) = segment ℝ Y (vNP P n) := by
    rw [nx_last3, ext_n2, ext_lt P X Z Y (by omega), vNP_n0]
  have hlast : segment ℝ (vNP P (n - 1)) (vNP P n) ∩ segment ℝ (vNP P n) (vNP P (n + 1)) = {vNP P n} := by
    have := adjP P (n - 1)
    rwa [hnn, show n - 1 + 2 = n + 1 by omega] at this
  refine simpleLoop_of_nat (extV P X Z Y) (by omega) ?_ ?_
  · -- adjacency
    intro k hk
    rcases (by omega : k + 3 ≤ n ∨ k + 2 = n ∨ k + 1 = n ∨ k = n ∨ k = n + 1 ∨ k = n + 2) with h | h | h | h | h | h
    · have := adjP P k
      rw [nx_lt3 (n := n) (k := k) (by omega), nx_lt3 (n := n) (k := k + 1) (by omega), ext_lt P X Z Y (by omega : k < n),
        ext_lt P X Z Y (by omega : k + 1 < n), ext_lt P X Z Y (by omega : k + 1 + 1 < n)]
      exact this
    · have hk1 : n - 1 = k + 1 := by omega
      have e2 : vNP P (k + 2) = vNP P n := congrArg (vNP P) h
      rw [nx_lt3 (n := n) (k := k) (by omega), nx_lt3 (n := n) (k := k + 1) (by omega), ext_lt P X Z Y (by omega : k < n),
        ext_lt P X Z Y (by omega : k + 1 < n), show k + 1 + 1 = n by omega, ext_n]
      have h1 := adjP P k
      rw [e2] at h1
      rw [hk1] at hXs
      apply Set.Subset.antisymm
      · rintro z ⟨hz1, hz2⟩
        have : z ∈ segment ℝ (vNP P k) (vNP P (k + 1)) ∩ segment ℝ (vNP P (k + 1)) (vNP P n) := ⟨hz1, hXs hz2⟩
        rw [h1] at this; exact this
      · intro z hz
        rw [Set.mem_singleton_iff] at hz
        subst hz
        exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
    · have hk1 : k = n - 1 := by omega
      rw [nx_lt3 (n := n) (k := k) (by omega), nx_lt3 (n := n) (k := k + 1) (by omega), ext_lt P X Z Y (by omega : k < n), h,
        ext_n, ext_n1, hk1]
      exact hab
    · rw [h, nx_lt3 (n := n) (k := n) (by omega), nx_lt3 (n := n) (k := n + 1) (by omega), ext_n, ext_n1, ext_n2]
      exact hbc
    · rw [h, nx_lt3 (n := n) (k := n + 1) (by omega), nx_last3, ext_n1, ext_n2, ext_lt P X Z Y (by omega : 0 < n), ← vNP_n0 P]
      exact hcd
    · rw [h, nx_last3, show nx (n + 3) 0 = 1 by unfold nx; rw [if_pos (by omega)], ext_n2, ext_lt P X Z Y (by omega : 0 < n),
        ext_lt P X Z Y (by omega : 1 < n), ← vNP_n0 P]
      rw [vNP_n1 P] at hd0
      exact hd0
  · -- non-adjacency
    intro k l hkl hl hk2 hx
    rcases (by omega : l + 2 ≤ n ∨ l + 1 = n ∨ l = n ∨ l = n + 1 ∨ l = n + 2) with hl1 | hl1 | hl1 | hl1 | hl1
    · rw [eo k (by omega), eo l (by omega)]
      exact nonadjP P (by omega) hk2 (by omega)
    · have hla : l = n - 1 := by omega
      rw [eo k (by omega), hla, ea]
      by_cases hk0 : k = 0
      · rw [hk0]
        rw [Set.disjoint_left]
        intro z hz1 hz2
        have hz3 : z ∈ segment ℝ (vNP P (n - 1)) (vNP P n) := hXs hz2
        have : z ∈ segment ℝ (vNP P (n - 1)) (vNP P n) ∩ segment ℝ (vNP P n) (vNP P (n + 1)) := by
          refine ⟨hz3, ?_⟩
          rw [vNP_n0 P, vNP_n1 P]
          exact hz1
        rw [hlast, Set.mem_singleton_iff] at this
        exact hXv (this ▸ hz2)
      · have := nonadjP P (i := k) (j := n - 1) (by omega) (by omega) (by omega)
        rw [hnn] at this
        exact Set.disjoint_of_subset_right hXs this
    · rw [hl1, eb, eo k (by omega)]
      by_cases hk0 : k = 0
      · rw [hk0]; exact hb0
      · exact hfb k (by omega) (by omega)
    · rw [hl1, ec]
      rcases (by omega : k + 2 ≤ n ∨ k + 1 = n) with hk3 | hk3
      · rw [eo k hk3]
        by_cases hk0 : k = 0
        · rw [hk0]; exact hc0
        · exact hfc k (by omega) hk3
      · have hk1 : k = n - 1 := by omega
        rw [hk1, ea]
        exact hac
    · rw [hl1, ed]
      have hk0 : k ≠ 0 := fun h0 => hx ⟨h0, by omega⟩
      rcases (by omega : k + 2 ≤ n ∨ k + 1 = n ∨ k = n) with hk3 | hk3 | hk3
      · rw [eo k hk3]
        exact hfd k (by omega) hk3
      · have hk1 : k = n - 1 := by omega
        rw [hk1, ea]
        exact had
      · rw [hk3, eb]
        exact hbd

end

end Erdos634.Draft.Wk53
