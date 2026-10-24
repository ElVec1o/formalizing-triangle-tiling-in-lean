import Mathlib
import Erdos634.Draft.LaczFormal23T

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 23 (B5), part U: the arithmetic of Theorem 23

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 23, pp.296-300), Beeson-Zhang.

`thm23_arith`: all the combinatorics and number theory of the proof of Theorem 23, from the data of part O (`conj_data`):
a triple of angles `pi A_l/n` with vertex data `cnt`, such that for every admissible `m` there is a conjugate triple `t` (`(A_l m) mod n`
or its complement) with the vertex equations, has (in some order) angles `(pi/12, pi/4, 2pi/3)`, `(pi/8, pi/4, 5pi/8)`,
`(pi/6, pi/6, 2pi/3)` or `(pi/4, pi/3, 5pi/12)`.
-/

namespace Erdos634.Laczkovich.L23U

open Erdos634.Laczkovich.L23P Erdos634.Laczkovich.L23Q Erdos634.Laczkovich.L23R Erdos634.Laczkovich.L23S
  Erdos634.Laczkovich.L23T

/-- the four triples of Theorem 23 (sorted) -/
def T4q (X Y Z : ℚ) : Prop :=
  (X = 1 / 12 ∧ Y = 1 / 4 ∧ Z = 2 / 3) ∨ (X = 1 / 8 ∧ Y = 1 / 4 ∧ Z = 5 / 8) ∨
  (X = 1 / 6 ∧ Y = 1 / 6 ∧ Z = 2 / 3) ∨ (X = 1 / 4 ∧ Y = 1 / 3 ∧ Z = 5 / 12)

macro "refute_tac" : tactic =>
  `(tactic| (intro σ; rcases perm3_cases σ with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
    simp only [a, b, c] <;> norm_num [L14q]))

theorem ref5a : Refutes 18 (fun j => (![3, 4, 11] j * 5) % 18) := by unfold Refutes; refute_tac
theorem ref5b : Refutes 18 (fun j => 18 - (![3, 4, 11] j * 5) % 18) := by unfold Refutes; refute_tac
theorem ref7a : Refutes 18 (fun j => (![3, 5, 10] j * 25) % 18) := by unfold Refutes; refute_tac
theorem ref7b : Refutes 18 (fun j => 18 - (![3, 5, 10] j * 25) % 18) := by unfold Refutes; refute_tac
theorem ref8a : Refutes 24 (fun j => (![4, 9, 11] j * 5) % 24) := by unfold Refutes; refute_tac
theorem ref8b : Refutes 24 (fun j => 24 - (![4, 9, 11] j * 5) % 24) := by unfold Refutes; refute_tac
theorem ref9a : Refutes 18 (fun j => (![3, 7, 8] j * 5) % 18) := by unfold Refutes; refute_tac
theorem ref9b : Refutes 18 (fun j => 18 - (![3, 7, 8] j * 5) % 18) := by unfold Refutes; refute_tac
theorem ref10a : Refutes 12 (fun j => (![2, 5, 5] j * 5) % 12) := by unfold Refutes; refute_tac
theorem ref10b : Refutes 12 (fun j => 12 - (![2, 5, 5] j * 5) % 12) := by unfold Refutes; refute_tac
theorem ref11a : Refutes 16 (fun j => (![4, 5, 7] j * 5) % 16) := by unfold Refutes; refute_tac
theorem ref11b : Refutes 16 (fun j => 16 - (![4, 5, 7] j * 5) % 16) := by unfold Refutes; refute_tac
theorem ref13a : Refutes 20 (fun j => (![5, 7, 8] j * 9) % 20) := by unfold Refutes; refute_tac
theorem ref13b : Refutes 20 (fun j => 20 - (![5, 7, 8] j * 9) % 20) := by unfold Refutes; refute_tac
theorem ref14a : Refutes 8 (fun j => (![2, 3, 3] j * 5) % 8) := by unfold Refutes; refute_tac
theorem ref14b : Refutes 8 (fun j => 8 - (![2, 3, 3] j * 5) % 8) := by unfold Refutes; refute_tac

theorem q_to_nat {n a p q : ℕ} (hn : 0 < n) (hq : 0 < q) (h : (a : ℚ) / n = (p : ℚ) / q) : a * q = p * n := by
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp at h
  have h' : a * q = n * p := by exact_mod_cast h
  rw [h', Nat.mul_comm]

set_option maxHeartbeats 8000000 in
/-- **The arithmetic of Theorem 23.** -/
theorem thm23_arith {X : Type*} [Fintype X] (n : ℕ) (A : Fin 3 → ℕ) (cnt : X → Fin 3 → ℕ) (o : X)
    (hn : 0 < n) (hA : ∀ l, 0 < A l ∧ A l < n) (hsum : A 0 + A 1 + A 2 = n) (hnr : ∀ l, 2 * A l ≠ n)
    (htot : ∀ l, ∑ V, cnt V l = ∑ V, cnt V 0)
    (hconj : ∀ m : ℕ, m.Coprime (4 * n) → m % 4 = 1 → ∃ t : Fin 3 → ℕ,
      ((∀ l, t l = (A l * m) % n) ∨ (∀ l, t l = n - (A l * m) % n)) ∧ ∑ l, t l = n ∧
      (∀ V, 2 * ∑ l, cnt V l * t l = n ∨ 2 * ∑ l, cnt V l * t l = 2 * n ∨ 2 * ∑ l, cnt V l * t l = 4 * n) ∧
      2 * ∑ l, cnt o l * t l = n) :
    ∃ ρ : Equiv.Perm (Fin 3), T4q ((A (ρ 0) : ℚ) / n) ((A (ρ 1) : ℚ) / n) ((A (ρ 2) : ℚ) / n) := by
  classical
  -- the original vertex equations (m = 1)
  have hcop1 : (1 : ℕ).Coprime (4 * n) := Nat.coprime_one_left _
  obtain ⟨t1, hs1, hsum1, hve1, ho1⟩ := hconj 1 hcop1 (by norm_num)
  have hA1 : ∀ l, (A l * 1) % n = A l := fun l => by simp [Nat.mod_eq_of_lt (hA l).2]
  have sign1 : ∀ t : Fin 3 → ℕ, ((∀ l, t l = (A l * 1) % n) ∨ (∀ l, t l = n - (A l * 1) % n)) →
      ∑ l, t l = n → ∀ l, t l = A l := by
    intro t hs hsum1
    rcases hs with h | h
    · intro l; rw [h, hA1]
    · exfalso
      have e0 := h 0; have e1 := h 1; have e2 := h 2
      rw [hA1] at e0 e1 e2
      rw [Fin.sum_univ_three] at hsum1
      have := (hA 0).2; have := (hA 1).2; have := (hA 2).2
      omega
  have ht1 : ∀ l, t1 l = A l := sign1 t1 hs1 hsum1
  have hveA : ∀ V, 2 * ∑ l, cnt V l * A l = n ∨ 2 * ∑ l, cnt V l * A l = 2 * n ∨ 2 * ∑ l, cnt V l * A l = 4 * n := by
    intro V; have := hve1 V; simp only [ht1] at this; exact this
  have hoA : 2 * ∑ l, cnt o l * A l = n := by simp only [ht1] at ho1; exact ho1
  -- a label with two corners at the origin
  obtain ⟨l0, hl0⟩ := exists_two n A cnt o (fun l => (hA l).1) hsum hnr hoA
  have key_le : ∀ (t : Fin 3 → ℕ), 2 * ∑ l, cnt o l * t l = n → 4 * t l0 ≤ n := by
    intro t ht
    have h1 : cnt o l0 * t l0 ≤ ∑ l, cnt o l * t l :=
      Finset.single_le_sum (f := fun l => cnt o l * t l) (fun l _ => Nat.zero_le _) (Finset.mem_univ l0)
    have h2 : 2 * t l0 ≤ cnt o l0 * t l0 := Nat.mul_le_mul_right _ hl0
    omega
  have hmulA : ∀ m : ℕ, m.Coprime (4 * n) → m % 4 = 1 →
      ∃ t : ℕ, (t = (A l0 * m) % n ∨ t = n - (A l0 * m) % n) ∧ 4 * t ≤ n := by
    intro m hm hm4
    obtain ⟨t, hs, _, _, ho⟩ := hconj m hm hm4
    exact ⟨t l0, by rcases hs with h | h; exact Or.inl (h l0); exact Or.inr (h l0), key_le t ho⟩
  have h4 : 4 * A l0 ≤ n := key_le A hoA
  have hq := quarter_A n (A l0) hn (hA l0).1 h4 hmulA
  -- the family of conjugates satisfies Step I
  have hF : Fam n A cnt o := by
    intro m hm hm4
    obtain ⟨t, hs, hsum', hve, ho⟩ := hconj m hm hm4
    refine ⟨t, hs, hsum', hve, ho, ?_⟩
    have hmn : m.Coprime n := Nat.Coprime.coprime_mul_left_right hm
    have hrp : ∀ l, 0 < (A l * m) % n ∧ (A l * m) % n < n := fun l => rem_pos hn (hA l).1 (hA l).2 hmn
    have h2r : ∀ l, 2 * ((A l * m) % n) ≠ n := fun l => two_rem_ne hn (hA l).1 (hA l).2 (hnr l) hmn
    have htp : ∀ l, 0 < t l := by
      intro l; rcases hs with h | h
      · rw [h]; exact (hrp l).1
      · rw [h]; have := hrp l; omega
    have htn : ∀ l, 2 * t l ≠ n := by
      intro l; rcases hs with h | h
      · rw [h]; exact h2r l
      · rw [h]; have := h2r l; have := hrp l; omega
    have hsum3 : t 0 + t 1 + t 2 = n := by rw [← hsum', Fin.sum_univ_three]
    have hl0t : t l0 = A l0 := by
      obtain ⟨t', ht', ht'4⟩ := hmulA m hm hm4
      have hsl : t l0 = (A l0 * m) % n ∨ t l0 = n - (A l0 * m) % n := by
        rcases hs with h | h; exact Or.inl (h l0); exact Or.inr (h l0)
      exact theta_l0 n (A l0) m (t l0) hn (hA l0).1 hq hm hm4 hsl (key_le t ho)
    refine stepI n t cnt o htp hsum3 htn htot hve ho ⟨l0, hl0, ?_⟩
    rw [hl0t]; omega
  -- the candidate list for A itself
  obtain ⟨ρ, hρ⟩ : L14s n A := by
    obtain ⟨t, hs, hsumt, _, _, hL⟩ := hF 1 hcop1 (by norm_num)
    have : t = A := funext (sign1 t hs hsumt)
    rw [this] at hL; exact hL
  refine ⟨ρ, ?_⟩
  unfold L14q at hρ
  unfold T4q
  have hq2 : ∀ (a p q : ℕ), 0 < q → (a : ℚ) / n = (p : ℚ) / q → a * q = p * n :=
    fun a p q hq h => q_to_nat hn hq (by simpa using h)
  rcases hρ with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
    ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
    ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · -- (1/12, 1/6, 3/4): excluded by counting
    exfalso
    have a0 := hq2 _ 1 12 (by norm_num) h0
    have a1 := hq2 _ 1 6 (by norm_num) h1
    have a2 := hq2 _ 3 4 (by norm_num) h2
    exact special_generic hF htot hveA hoA ρ (A (ρ 0)) (by have := (hA (ρ 0)).1; omega) (by omega)
      (Or.inr ⟨rfl, by omega, by omega⟩)
  · exact Or.inl ⟨h0, h1, h2⟩
  · exact Or.inr (Or.inl ⟨h0, h1, h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h0, h1, h2⟩))
  · -- (1/6, 2/9, 11/18)
    exfalso
    have a0 := hq2 _ 1 6 (by norm_num) h0
    have a1 := hq2 _ 2 9 (by norm_num) h1
    have a2 := hq2 _ 11 18 (by norm_num) h2
    obtain ⟨n', hn'⟩ : ∃ n', n = 18 * n' := ⟨n / 18, by omega⟩
    exact excl_entry hF ρ 18 n' 36 5 3 4 11 (by norm_num) (by omega) hn' (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ref5a ref5b
  · -- (1/6, 1/4, 7/12): excluded by counting
    exfalso
    have a0 := hq2 _ 1 6 (by norm_num) h0
    have a1 := hq2 _ 1 4 (by norm_num) h1
    have a2 := hq2 _ 7 12 (by norm_num) h2
    obtain ⟨n', hn'⟩ : ∃ n', n = 12 * n' := ⟨n / 12, by omega⟩
    exact special_generic hF htot hveA hoA ρ n' (by omega) hn' (Or.inl ⟨by omega, by omega, by omega⟩)
  · -- (1/6, 5/18, 5/9)
    exfalso
    have a0 := hq2 _ 1 6 (by norm_num) h0
    have a1 := hq2 _ 5 18 (by norm_num) h1
    have a2 := hq2 _ 5 9 (by norm_num) h2
    obtain ⟨n', hn'⟩ : ∃ n', n = 18 * n' := ⟨n / 18, by omega⟩
    exact excl_entry hF ρ 18 n' 36 25 3 5 10 (by norm_num) (by omega) hn' (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ref7a ref7b
  · -- (1/6, 3/8, 11/24)
    exfalso
    have a0 := hq2 _ 1 6 (by norm_num) h0
    have a1 := hq2 _ 3 8 (by norm_num) h1
    have a2 := hq2 _ 11 24 (by norm_num) h2
    obtain ⟨n', hn'⟩ : ∃ n', n = 24 * n' := ⟨n / 24, by omega⟩
    exact excl_entry hF ρ 24 n' 24 5 4 9 11 (by norm_num) (by omega) hn' (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ref8a ref8b
  · -- (1/6, 7/18, 4/9)
    exfalso
    have a0 := hq2 _ 1 6 (by norm_num) h0
    have a1 := hq2 _ 7 18 (by norm_num) h1
    have a2 := hq2 _ 4 9 (by norm_num) h2
    obtain ⟨n', hn'⟩ : ∃ n', n = 18 * n' := ⟨n / 18, by omega⟩
    exact excl_entry hF ρ 18 n' 36 5 3 7 8 (by norm_num) (by omega) hn' (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ref9a ref9b
  · -- (1/6, 5/12, 5/12)
    exfalso
    have a0 := hq2 _ 1 6 (by norm_num) h0
    have a1 := hq2 _ 5 12 (by norm_num) h1
    have a2 := hq2 _ 5 12 (by norm_num) h2
    obtain ⟨n', hn'⟩ : ∃ n', n = 12 * n' := ⟨n / 12, by omega⟩
    exact excl_entry hF ρ 12 n' 12 5 2 5 5 (by norm_num) (by omega) hn' (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ref10a ref10b
  · -- (1/4, 5/16, 7/16)
    exfalso
    have a0 := hq2 _ 1 4 (by norm_num) h0
    have a1 := hq2 _ 5 16 (by norm_num) h1
    have a2 := hq2 _ 7 16 (by norm_num) h2
    obtain ⟨n', hn'⟩ : ∃ n', n = 16 * n' := ⟨n / 16, by omega⟩
    exact excl_entry hF ρ 16 n' 16 5 4 5 7 (by norm_num) (by omega) hn' (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ref11a ref11b
  · exact Or.inr (Or.inr (Or.inr ⟨h0, h1, h2⟩))
  · -- (1/4, 7/20, 2/5)
    exfalso
    have a0 := hq2 _ 1 4 (by norm_num) h0
    have a1 := hq2 _ 7 20 (by norm_num) h1
    have a2 := hq2 _ 2 5 (by norm_num) h2
    obtain ⟨n', hn'⟩ : ∃ n', n = 20 * n' := ⟨n / 20, by omega⟩
    exact excl_entry hF ρ 20 n' 20 9 5 7 8 (by norm_num) (by omega) hn' (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ref13a ref13b
  · -- (1/4, 3/8, 3/8)
    exfalso
    have a0 := hq2 _ 1 4 (by norm_num) h0
    have a1 := hq2 _ 3 8 (by norm_num) h1
    have a2 := hq2 _ 3 8 (by norm_num) h2
    obtain ⟨n', hn'⟩ : ∃ n', n = 8 * n' := ⟨n / 8, by omega⟩
    exact excl_entry hF ρ 8 n' 8 5 2 3 3 (by norm_num) (by omega) hn' (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ref14a ref14b

end Erdos634.Laczkovich.L23U
