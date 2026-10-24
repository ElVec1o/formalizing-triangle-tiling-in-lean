-- Draft/LaczDCG19L1013B.lean -- Laczkovich, DCG 19 (1998), Lemmas 10, 12, 13 for the PRINTED system.  See LaczDCG19L1013A for the reading of the print.
--   (a) `lemma10_print`, `lemma12_print`, `lemma13_print`: the printed lemmas in the printed context (minimal in (i'), the context of the proof of Lemma 9): the existing theorems, restated with the printed bounds N > 8n+16, N > 120n.
--   (b) `lemma10_printedClass`, `lemma12_printedMin`, `lemma13_printedMin`: for a system with exact corner sums (i) that is minimal IN THAT CLASS (`PrintedIsMin`): the same conclusions with the
--       hypotheses shifted by n (N > 9n+16, N > 121n) because N_rel <= N_printed <= N_rel + n.
--   (c) `lemma9_dichotomy_printed`: for every (i)-system there is a relaxed-minimal S with S.N <= P.N and either S.N <= 120 n or every coordinate has denominator <= 2100 (the printed Case I / Case II split).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Lemmas 9-13), Beeson, Beeson-Zhang.
import Erdos634.Draft.LaczDCG19L1013A

open scoped BigOperators Classical

namespace Erdos634.Draft.LaczFormal4

namespace DCG19L1013

variable {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ}

/-- Lemma 10 (print context (i'), N minimal): two rows (corner or interior) with D != 0. -/
theorem lemma10_print (hv : ∀ l, 0 < v l) (hs : v 0 + v 1 + v 2 = 1)
    (haC : ∀ i, 0 < a i ∧ a i < 2 ∧ a i ≠ 1) (hsumA : ∑ i, a i < n) (S : MSys n a v) (hmin : S.IsMin) :
    ∃ (w w' : Fin 3 → ℕ) (c c' : ℝ), RowOf S w c ∧ RowOf S w' c' ∧
      Erdos634.Draft.LaczFormal.detD (w 0) (w 1) (w 2) (w' 0) (w' 1) (w' 2) ≠ 0 := by
  obtain ⟨w, w', c, c', h1, h2, -, -, -, -, hD⟩ := exists_detpair hv hs haC hsumA S hmin
  exact ⟨w, w', c, c', h1, h2, hD⟩

/-- Lemma 12, printed bound `N > 8n + 16`, context (i'), N minimal. -/
theorem lemma12_print (hv : ∀ l, 0 < v l) (hs : v 0 + v 1 + v 2 = 1) (hcor : ∀ i, a i < 2)
    (S : MSys n a v) (hmin : S.IsMin) (hN : 8 * n + 16 < S.N) (t u : Row) (htu : ({t, u} : Multiset Row) ≤ S.rows)
    (h1 : ∀ l, 0 < t.c l ∨ 0 < u.c l) :
    ∃ d : ℕ, 0 < d ∧ d ≤ max (D3 t u).natAbs 50 ∧ TriDen v d :=
  lemma12 hv hs hcor S hmin hN t u htu h1

/-- Lemma 13, printed bound `N > 120 n` (print has n >= 3), context (i'), N minimal. -/
theorem lemma13_print (hv : ∀ l, 0 < v l) (hs : v 0 + v 1 + v 2 = 1) (hcor : ∀ i, a i < 2)
    (S : MSys n a v) (hmin : S.IsMin) (hn : 0 < n) (hN : 120 * n < S.N) :
    ∀ l, ∃ d : ℕ, 0 < d ∧ d ≤ 2100 ∧ Den (v l) d :=
  lemma13 hv hs hcor S hmin hn hN

/-- Lemma 10 for a system with exact corner sums (i): the relaxed minimum (<= its N) has the determinant pair. -/
theorem lemma10_printedClass (hv : ∀ l, 0 < v l) (hs : v 0 + v 1 + v 2 = 1)
    (haC : ∀ i, 0 < a i ∧ a i < 2 ∧ a i ≠ 1) (hsumA : ∑ i, a i < n) (P : PrintedMSys n a v) :
    ∃ S : MSys n a v, S.IsMin ∧ S.N ≤ P.N ∧ ∃ (w w' : Fin 3 → ℕ) (c c' : ℝ), RowOf S w c ∧ RowOf S w' c' ∧
      Erdos634.Draft.LaczFormal.detD (w 0) (w 1) (w 2) (w' 0) (w' 1) (w' 2) ≠ 0 := by
  obtain ⟨S, hS⟩ := exists_min (⟨P.toMSys⟩ : Nonempty (MSys n a v))
  exact ⟨S, hS, hS P.toMSys, lemma10_print hv hs haC hsumA S hS⟩

/-- Lemma 12 for a `PrintedIsMin` system with `N > 9n + 16`: a relaxed-minimal system S with `N_S > 8n+16` exists, and the Lemma 12 conclusion holds for its rows. -/
theorem lemma12_printedMin (hv : ∀ l, 0 < v l) (hs : v 0 + v 1 + v 2 = 1) (hcor : ∀ i, a i < 2)
    (P : PrintedMSys n a v) (hP : P.IsMin) (hN : 9 * n + 16 < P.N) :
    ∃ S : MSys n a v, S.IsMin ∧ S.N ≤ P.N ∧ P.N ≤ S.N + n ∧ 8 * n + 16 < S.N ∧
      ∀ t u : Row, ({t, u} : Multiset Row) ≤ S.rows → (∀ l, 0 < t.c l ∨ 0 < u.c l) →
        ∃ d : ℕ, 0 < d ∧ d ≤ max (D3 t u).natAbs 50 ∧ TriDen v d := by
  obtain ⟨S, hS⟩ := exists_min (⟨P.toMSys⟩ : Nonempty (MSys n a v))
  obtain ⟨h1, h2⟩ := printed_min_vs_relaxed_min hs P hP S hS
  have hN' : 8 * n + 16 < S.N := by omega
  exact ⟨S, hS, h1, h2, hN', fun t u htu h => lemma12 hv hs hcor S hS hN' t u htu h⟩

/-- Lemma 13 for a `PrintedIsMin` system with `N > 121 n`: every coordinate has denominator <= 2100 (a statement about `v` alone). -/
theorem lemma13_printedMin (hv : ∀ l, 0 < v l) (hs : v 0 + v 1 + v 2 = 1) (hcor : ∀ i, a i < 2)
    (hn : 0 < n) (P : PrintedMSys n a v) (hP : P.IsMin) (hN : 121 * n < P.N) :
    ∀ l, ∃ d : ℕ, 0 < d ∧ d ≤ 2100 ∧ Den (v l) d := by
  obtain ⟨S, hS⟩ := exists_min (⟨P.toMSys⟩ : Nonempty (MSys n a v))
  obtain ⟨h1, h2⟩ := printed_min_vs_relaxed_min hs P hP S hS
  exact lemma13 hv hs hcor S hS hn (by omega)

/-- The printed Case I / Case II dichotomy for any (i)-system. -/
theorem lemma9_dichotomy_printed (hv : ∀ l, 0 < v l) (hs : v 0 + v 1 + v 2 = 1) (hcor : ∀ i, a i < 2)
    (hn : 0 < n) (P : PrintedMSys n a v) :
    ∃ S : MSys n a v, S.IsMin ∧ S.N ≤ P.N ∧
      (S.N ≤ 120 * n ∨ ∀ l, ∃ d : ℕ, 0 < d ∧ d ≤ 2100 ∧ Den (v l) d) := by
  obtain ⟨S, hS⟩ := exists_min (⟨P.toMSys⟩ : Nonempty (MSys n a v))
  refine ⟨S, hS, hS P.toMSys, ?_⟩
  by_cases h : S.N ≤ 120 * n
  · exact Or.inl h
  · exact Or.inr (lemma13 hv hs hcor S hS hn (by omega))

end DCG19L1013

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.DCG19L1013.lemma10_print
#print axioms Erdos634.Draft.LaczFormal4.DCG19L1013.lemma12_print
#print axioms Erdos634.Draft.LaczFormal4.DCG19L1013.lemma13_print
#print axioms Erdos634.Draft.LaczFormal4.DCG19L1013.lemma10_printedClass
#print axioms Erdos634.Draft.LaczFormal4.DCG19L1013.lemma12_printedMin
#print axioms Erdos634.Draft.LaczFormal4.DCG19L1013.lemma13_printedMin
#print axioms Erdos634.Draft.LaczFormal4.DCG19L1013.lemma9_dichotomy_printed
