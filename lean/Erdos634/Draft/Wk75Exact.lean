-- Draft/Wk75Exact.lean -- Laczkovich, DCG 19 (1998), Lemmas 11, 12, 13 for BOTH readings of the minimality in the proof of Lemma 9, with the PRINTED bounds.
--   READING A (the printed one, p.420: "we show that if we replace (i) by the weaker condition (i') ... fix ... (i'), (ii), (iii), (iv) ... such that N is minimal"):
--     `MSys.IsMin` (minimal in class (i')).  The theorems are the existing `lemma11/12/13`.
--   READING B (minimal in the class with (i) exact, `PrintedMSys.IsMin`): previously only with the shifted bounds N > 9n+16, N > 121n (`LaczDCG19L1013B`).  Here: the printed bounds.
--   Both follow from the common strengthening `lemma1x_sameCorners`: it suffices that N is minimal among the systems with the SAME corner rows
--   (the proofs of Lemmas 11-13 only ever replace interior rows).  Proof chain: `Wk75CCf..Wk75CCs`, a re-run of `LaczFormal4f..4s` under that hypothesis.
--   Witness (Lemma 11, reading B, non-vacuity of all hypotheses): `lemma11_exact_witness`.  Large-N hypotheses of 12, 13: see Wk75 RESULT (no instance).
-- NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 19 (1998), Lemmas 9-13), Beeson, Beeson-Zhang.
import Erdos634.Draft.LaczDCG19L1013A
import Erdos634.Draft.LaczFormal4x
import Erdos634.Draft.Wk75CCs

open scoped BigOperators Classical

namespace Erdos634.Draft.Wk75

open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4.DCG19L1013

variable {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ}

/-- N is minimal among the (i')-systems that have the same corner rows as `S`. -/
def MinSameCorners (S : MSys n a v) : Prop := ∀ S' : MSys n a v, S'.cc = S.cc → S.N ≤ S'.N

/-- Reading A implies the common hypothesis. -/
theorem minSameCorners_of_isMin (S : MSys n a v) (h : S.IsMin) : MinSameCorners S := fun S' _ => h S'

def toCC (S : MSys n a v) : CC.MSys n a v := ⟨S.cc, S.rows, S.hc, S.hrows, S.hcol, S.hiv⟩

def ofCC (S : CC.MSys n a v) : MSys n a v := ⟨S.cc, S.rows, S.hc, S.hrows, S.hcol, S.hiv⟩

theorem toCC_isMin (S : MSys n a v) (h : MinSameCorners S) : (toCC S).IsMin := fun S' hcc => h (ofCC S') hcc

/-- Reading B implies the common hypothesis: a system with the same corner rows as an exact one is exact. -/
theorem minSameCorners_of_printed (P : PrintedMSys n a v) (hP : P.IsMin) : MinSameCorners P.toMSys := by
  intro S' hcc
  have hc' : ∀ i, ∑ l, (S'.cc i l : ℝ) * v l = a i := by
    intro i
    rw [hcc]
    exact P.hc i
  exact hP ⟨S'.cc, S'.rows, hc', S'.hrows, S'.hcol, S'.hiv⟩

theorem lemma11_sameCorners (hv : ∀ l, 0 < v l) (hs : v 0 + v 1 + v 2 = 1) (S : MSys n a v) (hmin : MinSameCorners S)
    (t u : Row) (htu : ({t, u} : Multiset Row) ≤ S.rows) (h1 : ∀ l, 0 < t.c l ∨ 0 < u.c l) (h2 : ∃ l, 0 < t.c l ∧ 0 < u.c l) (hD : D3 t u = 0) :
    t.c 0 + u.c 0 = t.c 1 + u.c 1 ∧ t.c 1 + u.c 1 = t.c 2 + u.c 2 :=
  CC.lemma11 hv hs (toCC S) (toCC_isMin S hmin) t u htu h1 h2 hD

theorem lemma12_sameCorners (hv : ∀ l, 0 < v l) (hs : v 0 + v 1 + v 2 = 1) (hcor : ∀ i, a i < 2) (S : MSys n a v) (hmin : MinSameCorners S)
    (hN : 8 * n + 16 < S.N) (t u : Row) (htu : ({t, u} : Multiset Row) ≤ S.rows) (h1 : ∀ l, 0 < t.c l ∨ 0 < u.c l) :
    ∃ d : ℕ, 0 < d ∧ d ≤ max (D3 t u).natAbs 50 ∧ TriDen v d :=
  CC.lemma12 hv hs hcor (toCC S) (toCC_isMin S hmin) hN t u htu h1

theorem lemma13_sameCorners (hv : ∀ l, 0 < v l) (hs : v 0 + v 1 + v 2 = 1) (hcor : ∀ i, a i < 2) (S : MSys n a v) (hmin : MinSameCorners S)
    (hn : 0 < n) (hN : 120 * n < S.N) : ∀ l, ∃ d : ℕ, 0 < d ∧ d ≤ 2100 ∧ Den (v l) d :=
  CC.lemma13 hv hs hcor (toCC S) (toCC_isMin S hmin) hn hN

/-- **Lemma 11, reading B** (minimal with (i) exact). -/
theorem lemma11_exact (hv : ∀ l, 0 < v l) (hs : v 0 + v 1 + v 2 = 1) (P : PrintedMSys n a v) (hP : P.IsMin)
    (t u : Row) (htu : ({t, u} : Multiset Row) ≤ P.rows) (h1 : ∀ l, 0 < t.c l ∨ 0 < u.c l) (h2 : ∃ l, 0 < t.c l ∧ 0 < u.c l) (hD : D3 t u = 0) :
    t.c 0 + u.c 0 = t.c 1 + u.c 1 ∧ t.c 1 + u.c 1 = t.c 2 + u.c 2 :=
  lemma11_sameCorners hv hs P.toMSys (minSameCorners_of_printed P hP) t u htu h1 h2 hD

/-- **Lemma 12, reading B, printed bound `N > 8n + 16`.** -/
theorem lemma12_exact (hv : ∀ l, 0 < v l) (hs : v 0 + v 1 + v 2 = 1) (hcor : ∀ i, a i < 2) (P : PrintedMSys n a v) (hP : P.IsMin)
    (hN : 8 * n + 16 < P.N) (t u : Row) (htu : ({t, u} : Multiset Row) ≤ P.rows) (h1 : ∀ l, 0 < t.c l ∨ 0 < u.c l) :
    ∃ d : ℕ, 0 < d ∧ d ≤ max (D3 t u).natAbs 50 ∧ TriDen v d :=
  lemma12_sameCorners hv hs hcor P.toMSys (minSameCorners_of_printed P hP) hN t u htu h1

/-- **Lemma 13, reading B, printed bound `N > 120 n`.** -/
theorem lemma13_exact (hv : ∀ l, 0 < v l) (hs : v 0 + v 1 + v 2 = 1) (hcor : ∀ i, a i < 2) (P : PrintedMSys n a v) (hP : P.IsMin)
    (hn : 0 < n) (hN : 120 * n < P.N) : ∀ l, ∃ d : ℕ, 0 < d ∧ d ≤ 2100 ∧ Den (v l) d :=
  lemma13_sameCorners hv hs hcor P.toMSys (minSameCorners_of_printed P hP) hn hN

/-! ### Witness: all hypotheses of `lemma11_exact` hold on a real instance (n = 0, x = y = z = 1/3, rows (2,0,1), (0,2,1)). -/

noncomputable def P0 : PrintedMSys 0 (fun i => (Fin.elim0 i : ℝ)) vthird where
  cc := S0.cc
  rows := S0.rows
  hc := fun i => Fin.elim0 i
  hrows := S0.hrows
  hcol := S0.hcol
  hiv := S0.hiv

theorem P0_min : P0.IsMin := fun S' => S0_min S'.toMSys

theorem lemma11_exact_witness : rowT.c 0 + rowU.c 0 = rowT.c 1 + rowU.c 1 ∧ rowT.c 1 + rowU.c 1 = rowT.c 2 + rowU.c 2 := by
  refine lemma11_exact (v := vthird) (fun l => by simp [vthird]) (by simp [vthird]; norm_num) P0 P0_min rowT rowU (le_refl _) ?_ ?_ ?_
  · intro l
    fin_cases l <;> simp [rowT, rowU]
  · exact ⟨2, by simp [rowT], by simp [rowU]⟩
  · simp [D3, rowT, rowU]

end Erdos634.Draft.Wk75

#print axioms Erdos634.Draft.Wk75.lemma11_exact
#print axioms Erdos634.Draft.Wk75.lemma12_exact
#print axioms Erdos634.Draft.Wk75.lemma13_exact
#print axioms Erdos634.Draft.Wk75.lemma12_sameCorners
#print axioms Erdos634.Draft.Wk75.lemma11_exact_witness
