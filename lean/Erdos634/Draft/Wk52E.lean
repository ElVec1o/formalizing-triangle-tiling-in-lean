import Erdos634.Draft.Wk52D

/-!
# Wk52E: pairs of edges involving the unchanged edges of `A` (DCG 19 Lemma 7, atom R5s, part E)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
`nonadjV`, `adjV` restate `SimpleLoop.nonadj/adj` of `B.P` for the natural-number vertex function `vN B i = V_i` (`i < N`, cyclic), which removes the `Fin N` casts from everything below:
* `nonadjV`: edges `i` and `j`, `i + 2 <= j < N`, `(i, j) != (0, N - 1)`, are disjoint;  `adjV`: consecutive edges `i`, `i+1` meet only in `vN (i+1)`.
`KE B x = [V_{x+2}, V_{x+3}]` (`x < M`, `N = M + 3`).
* `K_K_disj`, `K_K_adj`; `E2_K_disj` (`x >= 1`), `E2_K0_adj` (`E2 ∩ KE 0 = {V_2}`); `K_E4_disj` (`x + 2 <= M`), `K_E4_adj` (`KE (M-1) ∩ E4 = {V_{N-1}}`).
-/

namespace Erdos634.Draft.Wk52

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49 Erdos634.Draft.Wk50
open Erdos634.Draft.Wk51
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

theorem fin_cast_val {N : ℕ} [NeZero N] {i : ℕ} (hi : i < N) : ((i : ℕ) : Fin N).val = i := by
  rw [Fin.val_natCast]; exact Nat.mod_eq_of_lt hi

section
variable {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m M : ℕ}

theorem nonadjV (B : PolyA γ δ) {i j : ℕ} (hj : j < B.N) (hij : i + 2 ≤ j) (hx : ¬ (i = 0 ∧ j = B.N - 1)) :
    Disjoint (segment ℝ (vN B i) (vN B (i + 1))) (segment ℝ (vN B j) (vN B (j + 1))) := by
  have hi : i < B.N := by omega
  have hi1 : i + 1 < B.N := by omega
  have := B.P.nonadj (i : Fin B.N) (j : Fin B.N) ?_ ?_ ?_
  · rw [vN_succ B i, vN_succ B j]; exact this
  · intro h
    have := congrArg Fin.val h
    rw [fin_cast_val hj, fin_cast_val hi] at this
    omega
  · intro h
    have h' : ((j : ℕ) : Fin B.N) = ((i + 1 : ℕ) : Fin B.N) := by rw [Nat.cast_add_one]; exact h
    have := congrArg Fin.val h'
    rw [fin_cast_val hj, fin_cast_val hi1] at this
    omega
  · intro h
    have h' : ((j + 1 : ℕ) : Fin B.N) = ((i : ℕ) : Fin B.N) := by rw [Nat.cast_add_one]; exact h
    have hm := congrArg Fin.val h'
    rw [Fin.val_natCast, fin_cast_val hi] at hm
    by_cases hc : j + 1 < B.N
    · rw [Nat.mod_eq_of_lt hc] at hm; omega
    · have hjN : j + 1 = B.N := by omega
      rw [hjN, Nat.mod_self] at hm
      exact hx ⟨hm.symm, by omega⟩

theorem adjV (B : PolyA γ δ) (i : ℕ) :
    segment ℝ (vN B i) (vN B (i + 1)) ∩ segment ℝ (vN B (i + 1)) (vN B (i + 2)) = {vN B (i + 1)} := by
  have := B.P.adj (i : Fin B.N)
  have e2 : vN B (i + 2) = B.P.v ((i : Fin B.N) + 2) := by
    show vN B ((i + 1) + 1) = _
    rw [vN_succ B (i + 1), Nat.cast_add_one, add_assoc, one_add_one_eq_two]
  rw [vN_succ B i, e2]
  exact this

/-- the unchanged edge `V_{x+2} V_{x+3}` -/
def KE (B : PolyA γ δ) (x : ℕ) : Set Plane := segment ℝ (vN B (x + 2)) (vN B (x + 3))

theorem KE_sub {x : ℕ} (hx : x < M) : KE B x ⊆ Kset B M :=
  fun p hp => Set.mem_iUnion₂.mpr ⟨x, Finset.mem_range.mpr hx, hp⟩

theorem K_K_disj (hN : B.N = M + 3) {x x' : ℕ} (hx' : x' < M) (h : x + 2 ≤ x') : Disjoint (KE B x) (KE B x') :=
  nonadjV B (i := x + 2) (j := x' + 2) (by omega) (by omega) (by omega)

theorem K_K_adj (x : ℕ) : KE B x ∩ KE B (x + 1) = {vN B (x + 3)} := adjV B (x + 2)

theorem E2_K_disj (H : RedOK B y t m) (hN : B.N = M + 3) (hS : SmallOK B m M) {x : ℕ} (hx : 1 ≤ x) (hxM : x < M) :
    Disjoint (E2 B m) (KE B x) := by
  have h1 : Disjoint (segment ℝ (B.P.v 1) (B.P.v (1 + 1))) (KE B x) := by
    have := nonadjV B (i := 1) (j := x + 2) (by omega) (by omega) (by omega)
    have e2 : vN B (1 + 1) = B.P.v (1 + 1) := vN_two B
    rw [vN_one B, e2] at this
    exact this
  have h2 : Disjoint (segment ℝ (B.P.v 1) (zg B m (2 * m - 1))) (KE B x) := (E2tail_K H hS).mono_right (KE_sub hxM)
  exact (h1.union_left h2).mono_left (E2_sub H)

theorem E2_K0_adj (H : RedOK B y t m) (hN : B.N = M + 3) (hS : SmallOK B m M) (hM : 0 < M) :
    E2 B m ∩ KE B 0 = {B.P.v (1 + 1)} := by
  have e2 : vN B (1 + 1) = B.P.v (1 + 1) := vN_two B
  have hK0 : KE B 0 = segment ℝ (vN B (1 + 1)) (vN B (1 + 2)) := rfl
  have hadj := adjV B 1
  rw [vN_one B, e2] at hadj
  apply Set.Subset.antisymm
  · rintro p ⟨hp1, hp2⟩
    rcases E2_sub H hp1 with h | h
    · have hp2' : p ∈ segment ℝ (vN B (1 + 1)) (vN B (1 + 2)) := hK0 ▸ hp2
      rw [e2] at hp2'
      have h' : p ∈ segment ℝ (B.P.v 1) (B.P.v (1 + 1)) ∩ segment ℝ (B.P.v (1 + 1)) (vN B (1 + 2)) := ⟨h, hp2'⟩
      rw [hadj] at h'
      exact h'
    · exact absurd (KE_sub hM hp2) (Set.disjoint_left.1 (E2tail_K H hS) h)
  · intro p hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    refine ⟨right_mem_segment ℝ _ _, ?_⟩
    rw [hK0, e2]
    exact left_mem_segment ℝ _ _

theorem K_E4_disj (H : RedOK B y t m) (hN : B.N = M + 3) (hS : SmallOK B m M) {x : ℕ} (hxM : x + 2 ≤ M) :
    Disjoint (KE B x) (E4 B m) := by
  have e3 : vN B (M + 2 + 1) = B.P.v 0 := by rw [show M + 2 + 1 = B.N by omega]; exact vN_N B
  have h1 : Disjoint (KE B x) (segment ℝ (B.P.v (0 - 1)) (B.P.v 0)) := by
    have := nonadjV B (i := x + 2) (j := M + 2) (by omega) (by omega) (by omega)
    rw [e3, vN_pred B hN] at this
    exact this
  have h2 : Disjoint (KE B x) (segment ℝ (B.P.v 0) (zg B m 0)) := (E4tail_K H hS).symm.mono_left (KE_sub (by omega : x < M))
  exact (h1.union_right h2).mono_right (E4_sub H)

theorem K_E4_adj (H : RedOK B y t m) {M' : ℕ} (hN : B.N = M' + 1 + 3) (hS : SmallOK B m (M' + 1)) :
    KE B M' ∩ E4 B m = {B.P.v (0 - 1)} := by
  have e3 : vN B (M' + 2 + 2) = B.P.v 0 := by rw [show M' + 2 + 2 = B.N by omega]; exact vN_N B
  have e2 : vN B (M' + 2 + 1) = B.P.v (0 - 1) := vN_pred B hN
  have hadj := adjV B (M' + 2)
  rw [e3, e2] at hadj
  apply Set.Subset.antisymm
  · rintro p ⟨hp1, hp2⟩
    rcases E4_sub H hp2 with h | h
    · have h' : p ∈ segment ℝ (vN B (M' + 2)) (B.P.v (0 - 1)) ∩ segment ℝ (B.P.v (0 - 1)) (B.P.v 0) := ⟨by
        have : KE B M' = segment ℝ (vN B (M' + 2)) (vN B (M' + 2 + 1)) := rfl
        rw [this, e2] at hp1; exact hp1, h⟩
      rw [hadj] at h'
      exact h'
    · exact absurd (KE_sub (by omega) hp1) (Set.disjoint_left.1 (E4tail_K H hS) h)
  · intro p hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    refine ⟨?_, left_mem_segment ℝ _ _⟩
    have : KE B M' = segment ℝ (vN B (M' + 2)) (vN B (M' + 2 + 1)) := rfl
    rw [this, e2]
    exact right_mem_segment ℝ _ _

end

end Erdos634.Draft.Wk52
