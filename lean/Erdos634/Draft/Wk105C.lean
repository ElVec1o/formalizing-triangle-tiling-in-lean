import Erdos634.Draft.Wk75Exact

/-!
# Wk105C: DCG 19 (1998), Lemmas 12 and 13 -- PARTIAL witness: every hypothesis EXCEPT the size bound on `N` (2026-12-01)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: the mathematics is Miklos Laczkovich's (DCG 19 (1998), Lemmas 9-13).

**THIS IS NOT A WITNESS for Lemma 12 or Lemma 13**: here `N = 13`, while Lemma 12 assumes `8 n + 16 < N` (that is `32 < N`) and Lemma 13 assumes `120 n < N` (`240 < N`).

Data, in the printed arithmetic setting of Lemma 9: `n = 2`, corner values `a = (1/3, 2/3)` (in `(0,2)`, different from 1, sum `< n`), `(x, y, z) = (5/33, 2/11, 2/3)`,
corner rows `(1,1,0)`, `(0,0,1)`, interior rows `(12,1,0)`, `(0,11,0)` and four times `(0,0,3)`, all with right side 2.
The system is minimal in both readings (`PrintedMSys.IsMin`, (i) exact; `MSys.IsMin`, class (i')), with `N = 13`; `t = (12,1,0)`, `u = (0,0,3)` cover the three coordinates.
-/

namespace Erdos634.Draft.Wk105C

open scoped BigOperators Classical
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4.DCG19L1013

noncomputable def aW : Fin 2 → ℝ := ![1 / 3, 2 / 3]
noncomputable def vW : Fin 3 → ℝ := ![5 / 33, 2 / 11, 2 / 3]

def ccW : Fin 2 → Fin 3 → ℕ := ![![1, 1, 0], ![0, 0, 1]]
def rT : Row := ⟨![12, 1, 0], 2⟩
def rW : Row := ⟨![0, 11, 0], 2⟩
def rU : Row := ⟨![0, 0, 3], 2⟩
def rowsW : Multiset Row := {rT, rW, rU, rU, rU, rU}

theorem mem_rowsW {t : Row} (h : t ∈ rowsW) : t = rT ∨ t = rW ∨ t = rU := by
  simp only [rowsW, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h
  tauto

theorem rowsW_col (l : Fin 3) : (rowsW.map (fun t => t.c l)).sum = rT.c l + rW.c l + 4 * rU.c l := by
  simp [rowsW]; ring

noncomputable def SW : PrintedMSys 2 aW vW where
  cc := ccW
  rows := rowsW
  hc := by
    intro i
    fin_cases i
    · simp [ccW, aW, vW, Fin.sum_univ_three]; norm_num
    · simp [ccW, aW, vW, Fin.sum_univ_three]
  hrows := by
    intro t ht
    rcases mem_rowsW ht with rfl | rfl | rfl
    · refine ⟨?_, Or.inr rfl⟩
      simp [Row.sum, rT, vW, Fin.sum_univ_three]; norm_num
    · refine ⟨?_, Or.inr rfl⟩
      simp [Row.sum, rW, vW, Fin.sum_univ_three]; norm_num
    · refine ⟨?_, Or.inr rfl⟩
      simp [Row.sum, rU, vW, Fin.sum_univ_three]; norm_num
  hcol := fun l => by
    simp only [rowsW_col, Fin.sum_univ_two]
    fin_cases l <;> simp [ccW, rT, rW, rU]
  hiv := by
    intro l l' h
    refine Or.inr ⟨rT, by simp [rowsW], ?_⟩
    revert h
    fin_cases l <;> fin_cases l' <;> simp [rT]

theorem SW_N : SW.N = 13 := by
  show ∑ i, ccW i 0 + (rowsW.map (fun t => t.c 0)).sum = 13
  rw [rowsW_col]
  simp [ccW, rT, rW, rU, Fin.sum_univ_two]

/-- The linear form of a row at `vW`, cleared of denominators. -/
theorem form_eq (c : Fin 3 → ℕ) : ∑ l, (c l : ℝ) * vW l = ((5 * c 0 + 6 * c 1 + 22 * c 2 : ℕ) : ℝ) / 33 := by
  simp [vW, Fin.sum_univ_three]; ring

theorem sum_lt_of_le_of_lt (s : Multiset Row) (f g : Row → ℕ) (hle : ∀ t ∈ s, f t ≤ g t) (hlt : ∃ t ∈ s, f t < g t) :
    (s.map f).sum < (s.map g).sum := by
  obtain ⟨t, ht, h⟩ := hlt
  exact Multiset.sum_lt_sum hle ⟨t, ht, h⟩

theorem le_sum_of_mem' (s : Multiset Row) (f : Row → ℕ) {t : Row} (ht : t ∈ s) : f t ≤ (s.map f).sum :=
  Multiset.le_sum_of_mem (Multiset.mem_map_of_mem f ht)

/-- **Lower bound**: every system of class (i') for this data has `N >= 13`. -/
theorem thirteen_le (S : MSys 2 aW vW) : 13 ≤ S.N := by
  have hc0 : S.cc 0 0 = 1 ∧ S.cc 0 1 = 1 := by
    have h := S.hc 0
    rw [form_eq] at h
    have hnn : (0 : ℝ) ≤ ((5 * S.cc 0 0 + 6 * S.cc 0 1 + 22 * S.cc 0 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have e : 5 * S.cc 0 0 + 6 * S.cc 0 1 + 22 * S.cc 0 2 = 11 := by
      have ha : aW 0 = 1 / 3 := by simp [aW]
      rcases h with h | h
      · rw [ha] at h
        have : ((5 * S.cc 0 0 + 6 * S.cc 0 1 + 22 * S.cc 0 2 : ℕ) : ℝ) = (11 : ℕ) := by push_cast at h ⊢; linarith
        exact_mod_cast this
      · rw [ha] at h; linarith
    omega
  have hc1 : S.cc 1 0 = S.cc 1 1 := by
    have h := S.hc 1
    rw [form_eq] at h
    have hnn : (0 : ℝ) ≤ ((5 * S.cc 1 0 + 6 * S.cc 1 1 + 22 * S.cc 1 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have e : 5 * S.cc 1 0 + 6 * S.cc 1 1 + 22 * S.cc 1 2 = 22 := by
      have ha : aW 1 = 2 / 3 := by simp [aW]
      rcases h with h | h
      · rw [ha] at h
        have : ((5 * S.cc 1 0 + 6 * S.cc 1 1 + 22 * S.cc 1 2 : ℕ) : ℝ) = (22 : ℕ) := by push_cast at h ⊢; linarith
        exact_mod_cast this
      · rw [ha] at h; linarith
    omega
  have hrow : ∀ t ∈ S.rows, t.c 0 = t.c 1 ∨ (t.c 0 = 12 ∧ t.c 1 = 1) ∨ (t.c 0 = 0 ∧ t.c 1 = 11) := by
    intro t ht
    obtain ⟨h, hb⟩ := S.hrows t ht
    unfold Row.sum at h
    rw [form_eq] at h
    have e : 5 * t.c 0 + 6 * t.c 1 + 22 * t.c 2 = 33 * t.b := by
      have : ((5 * t.c 0 + 6 * t.c 1 + 22 * t.c 2 : ℕ) : ℝ) = ((33 * t.b : ℕ) : ℝ) := by push_cast at h ⊢; linarith
      exact_mod_cast this
    rcases hb with hb | hb <;> rw [hb] at e <;> omega
  have hcol : (S.rows.map (fun t => t.c 1)).sum = (S.rows.map (fun t => t.c 0)).sum := by
    have h := S.hcol 1
    simp only [Fin.sum_univ_two] at h
    omega
  have hT : ∃ t ∈ S.rows, t.c 0 = 12 := by
    by_contra hcon
    push Not at hcon
    have hne : ∃ t ∈ S.rows, t.c 0 < t.c 1 := by
      rcases S.hiv 0 1 (by decide) with ⟨i, hi⟩ | ⟨t, ht, hne⟩
      · exfalso
        fin_cases i
        · exact hi (hc0.1.trans hc0.2.symm)
        · exact hi hc1
      · refine ⟨t, ht, ?_⟩
        rcases hrow t ht with h | ⟨h, -⟩ | ⟨h, h'⟩
        · exact absurd h hne
        · exact absurd h (hcon t ht)
        · omega
    have hle : ∀ t ∈ S.rows, t.c 0 ≤ t.c 1 := by
      intro t ht
      rcases hrow t ht with h | ⟨h, -⟩ | ⟨h, h'⟩
      · exact h.le
      · exact absurd h (hcon t ht)
      · omega
    have := sum_lt_of_le_of_lt S.rows (fun t => t.c 0) (fun t => t.c 1) hle hne
    omega
  obtain ⟨t, ht, h12⟩ := hT
  have h1 := le_sum_of_mem' S.rows (fun t => t.c 0) ht
  simp only [h12] at h1
  show 13 ≤ ∑ i, S.cc i 0 + (S.rows.map (fun t => t.c 0)).sum
  rw [Fin.sum_univ_two, hc0.1]
  omega

theorem SW_isMin : SW.IsMin := fun S' => by
  rw [SW_N]
  exact thirteen_le S'.toMSys

theorem SW_isMin_i' : SW.toMSys.IsMin := fun S' => by
  rw [PrintedMSys.toMSys_N, SW_N]
  exact thirteen_le S'

theorem aW_printed : (∀ i, 0 < aW i ∧ aW i < 2 ∧ aW i ≠ 1) ∧ ∑ i, aW i < (2 : ℕ) := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [aW] <;> norm_num
  · simp [aW, Fin.sum_univ_two]; norm_num

theorem vW_pos : ∀ l, 0 < vW l := by
  intro l; fin_cases l <;> simp [vW] <;> norm_num

theorem vW_sum : vW 0 + vW 1 + vW 2 = 1 := by simp [vW]; norm_num

/-- **PARTIAL witness** (not a witness): printed data and a minimal system satisfying every hypothesis of Lemmas 12 and 13 except the lower bound on `N`; here `N = 13`. -/
theorem lemma12_13_partial_witness :
    (∀ i, 0 < aW i ∧ aW i < 2 ∧ aW i ≠ 1) ∧ ∑ i, aW i < (2 : ℕ) ∧ (∀ l, 0 < vW l) ∧ vW 0 + vW 1 + vW 2 = 1 ∧
    ∃ S : PrintedMSys 2 aW vW, S.IsMin ∧ S.toMSys.IsMin ∧ S.N = 13 ∧ ({rT, rU} : Multiset Row) ≤ S.rows ∧
      (∀ l, 0 < rT.c l ∨ 0 < rU.c l) ∧ ¬ (8 * 2 + 16 < S.N) ∧ ¬ (120 * 2 < S.N) := by
  refine ⟨aW_printed.1, aW_printed.2, vW_pos, vW_sum, SW, SW_isMin, SW_isMin_i', SW_N, ?_, ?_, ?_, ?_⟩
  · show ({rT, rU} : Multiset Row) ≤ rowsW
    have e : rowsW = {rT, rU} + {rW, rU, rU, rU} := by
      simp only [rowsW, Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
    rw [e]
    exact Multiset.le_add_right _ _
  · intro l; fin_cases l <;> simp [rT, rU]
  · rw [SW_N]; norm_num
  · rw [SW_N]; norm_num

end Erdos634.Draft.Wk105C

#print axioms Erdos634.Draft.Wk105C.lemma12_13_partial_witness
