import Mathlib
import Erdos634.Draft.LaczFormal23Q
import Erdos634.Draft.LaczFormal23R
import Erdos634.Draft.LaczFormal23S

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 23 (B5), part T: exclusion by a conjugate, and the counting step (29)

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), proof of Theorem 23, pp.298-300), Beeson-Zhang.

* `Fam`: the family of conjugate data (one triple `t^m` for each admissible `m`) with the vertex equations and the Step-I conclusion.
* `Refutes d w`: no ordering of `(w_0, w_1, w_2)/d` is one of the fourteen candidates.
* `excl_generic`: if the original triple is a candidate with all entries `c_j n'`, `n = d n'`, and some admissible `m = m0` makes the
  conjugate triple (either sign) refuted, then `False` (the exclusions (28) of the printed proof).
* `count_contra`: the counting argument (29) for the triple `(pi/6, pi/4, 7pi/12)` and its conjugate `(pi/6, 3pi/4, pi/12)`.
-/

namespace Erdos634.Laczkovich.L23T

open Erdos634.Laczkovich.L23P Erdos634.Laczkovich.L23Q Erdos634.Laczkovich.L23S

/-- The family of conjugate data. -/
def Fam {X : Type*} [Fintype X] (n : ℕ) (A : Fin 3 → ℕ) (cnt : X → Fin 3 → ℕ) (o : X) : Prop :=
  ∀ m : ℕ, m.Coprime (4 * n) → m % 4 = 1 → ∃ t : Fin 3 → ℕ,
    ((∀ l, t l = (A l * m) % n) ∨ (∀ l, t l = n - (A l * m) % n)) ∧ ∑ l, t l = n ∧
    (∀ V, 2 * ∑ l, cnt V l * t l = n ∨ 2 * ∑ l, cnt V l * t l = 2 * n ∨ 2 * ∑ l, cnt V l * t l = 4 * n) ∧
    2 * ∑ l, cnt o l * t l = n ∧ L14s n t

def Refutes (d : ℕ) (w : Fin 3 → ℕ) : Prop :=
  ∀ σ : Equiv.Perm (Fin 3), ¬ L14q ((w (σ 0) : ℚ) / d) ((w (σ 1) : ℚ) / d) ((w (σ 2) : ℚ) / d)

theorem sum3 (f : Fin 3 → ℕ) (la lb lc : Fin 3) (hab : la ≠ lb) (hac : la ≠ lc) (hbc : lb ≠ lc) :
    ∑ l, f l = f la + f lb + f lc := by
  have : (Finset.univ : Finset (Fin 3)) = {la, lb, lc} := by
    revert la lb lc; decide
  rw [this, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
  ring

theorem count_contra {X : Type*} [Fintype X] (cnt : X → Fin 3 → ℕ) (o : X) (la lb lc : Fin 3)
    (hab : la ≠ lb) (hac : la ≠ lc) (hbc : lb ≠ lc)
    (htot : ∀ l, ∑ V, cnt V l = ∑ V, cnt V 0) (n' : ℕ) (hn' : 0 < n') (θ1 θ2 : Fin 3 → ℕ)
    (h1 : θ1 la = 2 * n' ∧ θ1 lb = 3 * n' ∧ θ1 lc = 7 * n')
    (h2 : θ2 la = 2 * n' ∧ θ2 lb = 9 * n' ∧ θ2 lc = n')
    (hve1 : ∀ V, 2 * ∑ l, cnt V l * θ1 l = 12 * n' ∨ 2 * ∑ l, cnt V l * θ1 l = 24 * n' ∨
      2 * ∑ l, cnt V l * θ1 l = 48 * n')
    (hve2 : ∀ V, 2 * ∑ l, cnt V l * θ2 l = 12 * n' ∨ 2 * ∑ l, cnt V l * θ2 l = 24 * n' ∨
      2 * ∑ l, cnt V l * θ2 l = 48 * n')
    (ho1 : 2 * ∑ l, cnt o l * θ1 l = 12 * n') (ho2 : 2 * ∑ l, cnt o l * θ2 l = 12 * n') : False := by
  have key : ∀ V, (2 * cnt V la + 3 * cnt V lb + 7 * cnt V lc = 6 ∨ 2 * cnt V la + 3 * cnt V lb + 7 * cnt V lc = 12 ∨
        2 * cnt V la + 3 * cnt V lb + 7 * cnt V lc = 24) ∧
      (2 * cnt V la + 9 * cnt V lb + cnt V lc = 6 ∨ 2 * cnt V la + 9 * cnt V lb + cnt V lc = 12 ∨
        2 * cnt V la + 9 * cnt V lb + cnt V lc = 24) := by
    intro V
    have e1 := hve1 V
    have e2 := hve2 V
    rw [sum3 (fun l => cnt V l * θ1 l) la lb lc hab hac hbc, h1.1, h1.2.1, h1.2.2] at e1
    rw [sum3 (fun l => cnt V l * θ2 l) la lb lc hab hac hbc, h2.1, h2.2.1, h2.2.2] at e2
    constructor
    · rcases e1 with h | h | h
      · left; exact Nat.eq_of_mul_eq_mul_left hn' (by linarith)
      · right; left; exact Nat.eq_of_mul_eq_mul_left hn' (by linarith)
      · right; right; exact Nat.eq_of_mul_eq_mul_left hn' (by linarith)
    · rcases e2 with h | h | h
      · left; exact Nat.eq_of_mul_eq_mul_left hn' (by linarith)
      · right; left; exact Nat.eq_of_mul_eq_mul_left hn' (by linarith)
      · right; right; exact Nat.eq_of_mul_eq_mul_left hn' (by linarith)
  have keyo : 2 * cnt o la + 3 * cnt o lb + 7 * cnt o lc = 6 ∧ 2 * cnt o la + 9 * cnt o lb + cnt o lc = 6 := by
    have e1 := ho1
    have e2 := ho2
    rw [sum3 (fun l => cnt o l * θ1 l) la lb lc hab hac hbc, h1.1, h1.2.1, h1.2.2] at e1
    rw [sum3 (fun l => cnt o l * θ2 l) la lb lc hab hac hbc, h2.1, h2.2.1, h2.2.2] at e2
    exact ⟨Nat.eq_of_mul_eq_mul_left hn' (by linarith), Nat.eq_of_mul_eq_mul_left hn' (by linarith)⟩
  have hlt : ∑ V, 3 * cnt V lb < ∑ V, (2 * cnt V la + cnt V lc) := by
    apply Finset.sum_lt_sum
    · intro V _
      have := key V
      omega
    · refine ⟨o, Finset.mem_univ _, ?_⟩
      omega
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, htot lb, htot lc, htot la] at hlt
  omega

theorem conj_values {n n' d M m0 : ℕ} (A t c : Fin 3 → ℕ) (ρ : Equiv.Perm (Fin 3)) (hd : 0 < d)
    (hnd : n = d * n') (hA' : ∀ j, A (ρ j) = c j * n') (hdM : d ∣ M) (m : ℕ) (hm : m % M = m0)
    (ht : (∀ l, t l = (A l * m) % n) ∨ (∀ l, t l = n - (A l * m) % n)) :
    (∀ j, t (ρ j) = n' * ((c j * m0) % d)) ∨ (∀ j, t (ρ j) = n' * (d - (c j * m0) % d)) := by
  rcases ht with h | h
  · left; intro j; rw [h, hA', conj_form n n' d (c j) m M m0 hnd hdM hm]
  · right; intro j
    rw [h, hA', conj_form n n' d (c j) m M m0 hnd hdM hm]
    have hu : (c j * m0) % d < d := Nat.mod_lt _ hd
    obtain ⟨e, he⟩ : ∃ e, d = (c j * m0) % d + e := ⟨d - (c j * m0) % d, by omega⟩
    have h2 : d - (c j * m0) % d = e := by omega
    rw [h2, hnd]
    set u := (c j * m0) % d
    rw [he]
    have : (u + e) * n' = n' * u + n' * e := by ring
    rw [this]; omega

theorem get_m {n d n' M m0 : ℕ} (hd : 0 < d) (hn' : 0 < n') (hnd : n = d * n') (h4M : 4 ∣ M) (hMd : M ∣ 4 * d)
    (hm0 : m0 < M) (hm04 : m0 % 4 = 1) (hcop : Nat.Coprime m0 M) :
    ∃ m : ℕ, m.Coprime (4 * n) ∧ m % 4 = 1 ∧ m % M = m0 := by
  have hn : 0 < n := by rw [hnd]; positivity
  have hMn : M ∣ 4 * n := by
    rw [hnd, ← mul_assoc]; exact Dvd.dvd.mul_right hMd n'
  obtain ⟨m, hmc, hmM⟩ := exists_adm n M m0 hn hMn hcop
  have hmM' : m % M = m0 := by rw [hmM]; exact Nat.mod_eq_of_lt hm0
  refine ⟨m, hmc, ?_, hmM'⟩
  have h1 : m % 4 = (m % M) % 4 := (Nat.mod_mod_of_dvd m h4M).symm
  rw [h1, hmM', hm04]

theorem excl_generic {X : Type*} [Fintype X] {n : ℕ} {A : Fin 3 → ℕ} {cnt : X → Fin 3 → ℕ} {o : X}
    (hF : Fam n A cnt o) (d n' M m0 : ℕ) (c : Fin 3 → ℕ) (ρ : Equiv.Perm (Fin 3))
    (hd : 0 < d) (hn' : 0 < n') (hnd : n = d * n') (hA' : ∀ j, A (ρ j) = c j * n') (hdM : d ∣ M)
    (h4M : 4 ∣ M) (hMd : M ∣ 4 * d) (hm0 : m0 < M) (hm04 : m0 % 4 = 1) (hcop : Nat.Coprime m0 M)
    (hr1 : Refutes d (fun j => (c j * m0) % d)) (hr2 : Refutes d (fun j => d - (c j * m0) % d)) : False := by
  obtain ⟨m, hmc, hm4, hmM⟩ := get_m hd hn' hnd h4M hMd hm0 hm04 hcop
  obtain ⟨t, hsign, hsum, hve, ho, ρ', hq⟩ := hF m hmc hm4
  have hvals := conj_values A t c ρ hd hnd hA' hdM m hmM hsign
  have hσ : ∀ i, t (ρ' i) = t (ρ ((ρ.symm * ρ') i)) := by
    intro i; simp
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hn'Q : (n' : ℚ) ≠ 0 := by exact_mod_cast hn'.ne'
  rcases hvals with hv | hv
  · apply hr1 (ρ.symm * ρ')
    have e : ∀ i, ((t (ρ' i) : ℕ) : ℚ) / n = (((c ((ρ.symm * ρ') i) * m0) % d : ℕ) : ℚ) / d := by
      intro i
      rw [hσ i, hv ((ρ.symm * ρ') i), hnd]
      push_cast
      field_simp
    rw [e, e, e] at hq
    exact hq
  · apply hr2 (ρ.symm * ρ')
    have hlt : ∀ j, (c j * m0) % d < d := fun j => Nat.mod_lt _ hd
    have e : ∀ i, ((t (ρ' i) : ℕ) : ℚ) / n = ((d - (c ((ρ.symm * ρ') i) * m0) % d : ℕ) : ℚ) / d := by
      intro i
      rw [hσ i, hv ((ρ.symm * ρ') i), hnd]
      push_cast
      field_simp
    rw [e, e, e] at hq
    exact hq

/-- an entry (three values) in the form used by `excl_generic` -/
theorem excl_entry {X : Type*} [Fintype X] {n : ℕ} {A : Fin 3 → ℕ} {cnt : X → Fin 3 → ℕ} {o : X}
    (hF : Fam n A cnt o) (ρ : Equiv.Perm (Fin 3)) (d n' M m0 c0 c1 c2 : ℕ)
    (hd : 0 < d) (hn' : 0 < n') (hnd : n = d * n') (h0 : A (ρ 0) = c0 * n') (h1 : A (ρ 1) = c1 * n')
    (h2 : A (ρ 2) = c2 * n') (hdM : d ∣ M) (h4M : 4 ∣ M) (hMd : M ∣ 4 * d) (hm0 : m0 < M)
    (hm04 : m0 % 4 = 1) (hcop : Nat.Coprime m0 M)
    (hr1 : Refutes d (fun j => (![c0, c1, c2] j * m0) % d))
    (hr2 : Refutes d (fun j => d - (![c0, c1, c2] j * m0) % d)) : False := by
  refine excl_generic hF d n' M m0 ![c0, c1, c2] ρ hd hn' hnd ?_ hdM h4M hMd hm0 hm04 hcop hr1 hr2
  intro j
  fin_cases j
  · simpa using h0
  · simpa using h1
  · simpa using h2

theorem special_generic {X : Type*} [Fintype X] {n : ℕ} {A : Fin 3 → ℕ} {cnt : X → Fin 3 → ℕ} {o : X}
    (hF : Fam n A cnt o) (htot : ∀ l, ∑ V, cnt V l = ∑ V, cnt V 0)
    (hveA : ∀ V, 2 * ∑ l, cnt V l * A l = n ∨ 2 * ∑ l, cnt V l * A l = 2 * n ∨ 2 * ∑ l, cnt V l * A l = 4 * n)
    (hoA : 2 * ∑ l, cnt o l * A l = n) (ρ : Equiv.Perm (Fin 3)) (n' : ℕ) (hn' : 0 < n') (hnd : n = 12 * n')
    (hA : (A (ρ 0) = 2 * n' ∧ A (ρ 1) = 3 * n' ∧ A (ρ 2) = 7 * n') ∨
      (A (ρ 0) = n' ∧ A (ρ 1) = 2 * n' ∧ A (ρ 2) = 9 * n')) : False := by
  have hd : (0 : ℕ) < 12 := by norm_num
  obtain ⟨m, hmc, hm4, hmM⟩ := get_m (n := n) (d := 12) (n' := n') (M := 12) (m0 := 5) hd hn' hnd
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨t, hsign, hsum, hve, ho, _⟩ := hF m hmc hm4
  have hc : ∃ c : Fin 3 → ℕ, (∀ j, A (ρ j) = c j * n') ∧
      ((c = ![2, 3, 7]) ∨ (c = ![1, 2, 9])) := by
    rcases hA with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩
    · refine ⟨![2, 3, 7], fun j => ?_, Or.inl rfl⟩
      fin_cases j <;> simp [a0, a1, a2]
    · refine ⟨![1, 2, 9], fun j => ?_, Or.inr rfl⟩
      fin_cases j <;> simp [a0, a1, a2]
  obtain ⟨c, hAc, hcc⟩ := hc
  have hvals := conj_values A t c ρ hd hnd hAc (dvd_refl 12) m hmM hsign
  have hsum3 : t (ρ 0) + t (ρ 1) + t (ρ 2) = n := by
    rw [← hsum, ← Equiv.sum_comp ρ t, Fin.sum_univ_three]
  have hd01 : ρ 0 ≠ ρ 1 := fun h => by simpa using ρ.injective h
  have hd02 : ρ 0 ≠ ρ 2 := fun h => by simpa using ρ.injective h
  have hd12 : ρ 1 ≠ ρ 2 := fun h => by simpa using ρ.injective h
  have vA1 : ∀ V, 2 * ∑ l, cnt V l * A l = 12 * n' ∨ 2 * ∑ l, cnt V l * A l = 24 * n' ∨
      2 * ∑ l, cnt V l * A l = 48 * n' := by
    intro V; rcases hveA V with h | h | h
    · left; omega
    · right; left; omega
    · right; right; omega
  have oA1 : 2 * ∑ l, cnt o l * A l = 12 * n' := by omega
  have vT : ∀ V, 2 * ∑ l, cnt V l * t l = 12 * n' ∨ 2 * ∑ l, cnt V l * t l = 24 * n' ∨
      2 * ∑ l, cnt V l * t l = 48 * n' := by
    intro V; rcases hve V with h | h | h
    · left; omega
    · right; left; omega
    · right; right; omega
  have oT : 2 * ∑ l, cnt o l * t l = 12 * n' := by omega
  rcases hcc with rfl | rfl
  · -- the triple (pi/6, pi/4, 7 pi/12)
    obtain ⟨a0, a1, a2⟩ : A (ρ 0) = 2 * n' ∧ A (ρ 1) = 3 * n' ∧ A (ρ 2) = 7 * n' := by
      rcases hA with h | h
      · exact h
      · exfalso
        have e0 := hAc 0; have e1 := hAc 1
        simp at e0 e1; obtain ⟨b0, b1, b2⟩ := h; omega
    rcases hvals with hv | hv
    · exfalso
      have e0 := hv 0; have e1 := hv 1; have e2 := hv 2
      simp at e0 e1 e2
      omega
    · have e0 := hv 0; have e1 := hv 1; have e2 := hv 2
      simp at e0 e1 e2
      exact count_contra cnt o (ρ 0) (ρ 1) (ρ 2) hd01 hd02 hd12 htot n' hn' A t
        ⟨a0, a1, a2⟩ ⟨by omega, by omega, by omega⟩ vA1 vT oA1 oT
  · -- the triple (pi/12, pi/6, 3 pi/4)
    obtain ⟨a0, a1, a2⟩ : A (ρ 0) = n' ∧ A (ρ 1) = 2 * n' ∧ A (ρ 2) = 9 * n' := by
      rcases hA with h | h
      · exfalso
        have e0 := hAc 0; have e1 := hAc 1
        simp at e0 e1; obtain ⟨b0, b1, b2⟩ := h; omega
      · exact h
    rcases hvals with hv | hv
    · exfalso
      have e0 := hv 0; have e1 := hv 1; have e2 := hv 2
      simp at e0 e1 e2
      omega
    · have e0 := hv 0; have e1 := hv 1; have e2 := hv 2
      simp at e0 e1 e2
      exact count_contra cnt o (ρ 1) (ρ 2) (ρ 0) hd12 hd01.symm hd02.symm htot n' hn' t A
        ⟨by omega, by omega, by omega⟩ ⟨a1, a2, a0⟩ vT vA1 oT oA1

end Erdos634.Laczkovich.L23T
