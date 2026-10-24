-- Draft/LaczDCG19L1013A.lean -- Laczkovich, DCG 19 (1998), Sect. 3: the PRINTED system (i) of Lemma 9 versus the printed proof's weaker (i'), minimality, and Lemmas 10, 12, 13.
--   READING OF THE PRINT (p.420): the proof of Lemma 9 says "we show that if we replace (i) by the weaker condition (i'), then the statement is still true ... fix m, p_i, q_i, r_i, b_i satisfying
--   (i'), (ii), (iii), (iv) with N minimal."  Lemmas 10, 12, 13 are stated inside that proof, so "N minimal" there means minimal in the class (i') = `LaczFormal4.MSys`.  This file ALSO defines the
--   class with (i) only (`PrintedMSys`, corner sums exactly a_i), shows it embeds in `MSys` with the same N, and proves  N_rel <= N_printed <= N_rel + n  (add (1,1,1) to every corner row that used a_i - 1).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Lemmas 9-13), Beeson, Beeson-Zhang.
import Erdos634.Draft.LaczFormal4t
import Erdos634.Draft.LaczFormal4u
import Erdos634.Draft.LaczFormal4n
import Erdos634.Draft.LaczFormal4s

open scoped BigOperators Classical

namespace Erdos634.Draft.LaczFormal4

namespace DCG19L1013

/-- The system of Lemma 9 with condition (i) exactly as printed: corner sums equal `a_i`. -/
structure PrintedMSys (n : ℕ) (a : Fin n → ℝ) (v : Fin 3 → ℝ) where
  cc : Fin n → Fin 3 → ℕ
  rows : Multiset Row
  hc : ∀ i, ∑ l, (cc i l : ℝ) * v l = a i
  hrows : ∀ t ∈ rows, t.sum v = t.b ∧ (t.b = 1 ∨ t.b = 2)
  hcol : ∀ l, ∑ i, cc i l + (rows.map (fun t => t.c l)).sum = ∑ i, cc i 0 + (rows.map (fun t => t.c 0)).sum
  hiv : ∀ l l', l ≠ l' → (∃ i, cc i l ≠ cc i l') ∨ ∃ t ∈ rows, t.c l ≠ t.c l'

variable {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ}

def PrintedMSys.N (S : PrintedMSys n a v) : ℕ := ∑ i, S.cc i 0 + (S.rows.map (fun t => t.c 0)).sum

/-- Minimality of N over the printed class (i). -/
def PrintedMSys.IsMin (S : PrintedMSys n a v) : Prop := ∀ S' : PrintedMSys n a v, S.N ≤ S'.N

/-- (i) implies (i'). -/
def PrintedMSys.toMSys (S : PrintedMSys n a v) : MSys n a v where
  cc := S.cc
  rows := S.rows
  hc := fun i => Or.inl (S.hc i)
  hrows := S.hrows
  hcol := S.hcol
  hiv := S.hiv

theorem PrintedMSys.toMSys_N (S : PrintedMSys n a v) : S.toMSys.N = S.N := rfl

/-- From a relaxed system (i') build a printed one (i): add `(1,1,1)` to each corner row whose sum is `a_i - 1`.  `N` rises by the number `k <= n` of such rows. -/
theorem MSys.exists_printed (hs : v 0 + v 1 + v 2 = 1) (S : MSys n a v) :
    ∃ P : PrintedMSys n a v, P.N ≤ S.N + n := by
  let e : Fin n → ℕ := fun i => if ∑ l, (S.cc i l : ℝ) * v l = a i then 0 else 1
  have he : ∀ i, e i ≤ 1 := fun i => by simp only [e]; split_ifs <;> omega
  have hsumv : ∀ i, ∑ l, ((S.cc i l + e i : ℕ) : ℝ) * v l = a i := by
    intro i
    have h1 : ∑ l, ((S.cc i l + e i : ℕ) : ℝ) * v l = ∑ l, (S.cc i l : ℝ) * v l + (e i : ℝ) * (v 0 + v 1 + v 2) := by
      simp only [Fin.sum_univ_three, Nat.cast_add]; ring
    rw [h1, hs]
    by_cases h : ∑ l, (S.cc i l : ℝ) * v l = a i
    · simp [e, h]
    · have h' := (S.hc i).resolve_left h
      simp only [e, h, if_false]; push_cast; linarith
  have hcolsum : ∀ l, ∑ i, (S.cc i l + e i) = ∑ i, S.cc i l + ∑ i, e i := fun l => by rw [Finset.sum_add_distrib]
  refine ⟨{ cc := fun i l => S.cc i l + e i, rows := S.rows, hc := hsumv, hrows := S.hrows, hcol := ?_, hiv := ?_ }, ?_⟩
  · intro l
    have := S.hcol l
    simp only [hcolsum]
    omega
  · intro l l' hll
    rcases S.hiv l l' hll with ⟨i, hi⟩ | h
    · left; exact ⟨i, by show S.cc i l + e i ≠ S.cc i l' + e i; omega⟩
    · right; exact h
  · have hk : ∑ i, e i ≤ n := by
      calc ∑ i, e i ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum (fun i _ => he i)
        _ = n := by simp
    show ∑ i, (S.cc i 0 + e i) + (S.rows.map (fun t => t.c 0)).sum ≤ S.N + n
    rw [hcolsum 0]
    unfold MSys.N
    omega

/-- The printed minimum and the relaxed minimum differ by at most `n`: if `P` is printed-minimal and `S` relaxed-minimal then `S.N <= P.N <= S.N + n`. -/
theorem printed_min_vs_relaxed_min (hs : v 0 + v 1 + v 2 = 1) (P : PrintedMSys n a v) (hP : P.IsMin)
    (S : MSys n a v) (hS : S.IsMin) : S.N ≤ P.N ∧ P.N ≤ S.N + n := by
  refine ⟨hS P.toMSys, ?_⟩
  obtain ⟨P', hP'⟩ := MSys.exists_printed hs S
  exact le_trans (hP P') hP'

/-- A printed system exists => a printed-minimal one exists. -/
theorem exists_printed_min (h : Nonempty (PrintedMSys n a v)) : ∃ P : PrintedMSys n a v, P.IsMin := by
  have hex : ∃ k, ∃ S : PrintedMSys n a v, S.N = k := by
    obtain ⟨S⟩ := h
    exact ⟨_, S, rfl⟩
  obtain ⟨S, hS⟩ := Nat.find_spec hex
  refine ⟨S, fun S' => ?_⟩
  rw [hS]
  exact Nat.find_min' hex ⟨S', rfl⟩

end DCG19L1013

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.DCG19L1013.printed_min_vs_relaxed_min
#print axioms Erdos634.Draft.LaczFormal4.DCG19L1013.exists_printed_min
