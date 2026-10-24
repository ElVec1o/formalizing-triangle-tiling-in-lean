-- Draft/LaczFormal4x.lean -- NON-VACUITY of Laczkovich DCG 19 (1998) Lemma 11 (`lemma11`, LaczFormal4h): a concrete system of MINIMAL N and two rows satisfying all its hypotheses.
--   v = (1/3,1/3,1/3), no corners (n = 0), interior rows t = (2,0,1), u = (0,2,1) with b = 1: equal column sums N = 2, (iv) holds, N = 2 is minimal (N <= 1 forces the single row (1,1,1), which violates (iv)),
--   every coordinate is used by t or u, coordinate 2 is used by both, D_tu = 0; the conclusion p_t+p_u = q_t+q_u = r_t+r_u = 2 holds.
--   (Lemmas 12 and 13 need N > 8n+16 resp. N > 120n for a MINIMAL system: no instance is constructed; NOT witnessed.)
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Lemma 11), Beeson, Beeson-Zhang.
import Erdos634.Draft.LaczFormal4h
import Erdos634.Draft.LaczFormal4w

open scoped BigOperators Classical

namespace Erdos634.Draft.LaczFormal4

noncomputable def vthird : Fin 3 → ℝ := fun _ => 1 / 3

def rowT : Row := ⟨![2, 0, 1], 1⟩
def rowU : Row := ⟨![0, 2, 1], 1⟩

noncomputable def S0 : MSys 0 (fun i => (Fin.elim0 i : ℝ)) vthird where
  cc := fun i => Fin.elim0 i
  rows := {rowT, rowU}
  hc := fun i => Fin.elim0 i
  hrows := by
    intro t ht
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · refine ⟨?_, Or.inl rfl⟩
      simp [Row.sum, rowT, vthird, Fin.sum_univ_three]; norm_num
    · refine ⟨?_, Or.inl rfl⟩
      simp [Row.sum, rowU, vthird, Fin.sum_univ_three]; norm_num
  hcol := by
    intro l
    fin_cases l <;> simp [rowT, rowU]
  hiv := by
    intro l l' hll
    right
    fin_cases l <;> fin_cases l' <;> simp at hll <;> simp [rowT, rowU]
    all_goals first | exact ⟨rowT, by simp, by simp [rowT]⟩ | exact ⟨rowU, by simp, by simp [rowU]⟩ | skip

theorem S0_N : S0.N = 2 := by
  simp [MSys.N, S0, rowT, rowU]

theorem S0_min : S0.IsMin := by
  intro S'
  rw [S0_N]
  by_contra hlt
  push Not at hlt
  have hN1 : S'.N ≤ 1 := by omega
  rcases S'.hiv 0 1 (by decide) with ⟨i, -⟩ | ⟨t, ht, hne⟩
  · exact Fin.elim0 i
  · obtain ⟨hteq, hb⟩ := S'.hrows t ht
    have hle : ∀ l, t.c l ≤ S'.N := by
      intro l
      have h := S'.col_eq l
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at h
      rw [← h]
      exact Multiset.le_sum_of_mem (m := S'.rows.map (fun w => w.c l)) (a := t.c l) (Multiset.mem_map.2 ⟨t, ht, rfl⟩)
    have hb1 : (1 : ℝ) ≤ t.b := by rcases hb with h | h <;> simp [h]
    unfold Row.sum at hteq
    rw [Fin.sum_univ_three] at hteq
    simp only [vthird] at hteq
    have h0 := hle 0
    have h1 := hle 1
    have h2 := hle 2
    have : (3 : ℝ) ≤ (t.c 0 : ℝ) + t.c 1 + t.c 2 := by linarith
    have : 3 ≤ t.c 0 + t.c 1 + t.c 2 := by exact_mod_cast this
    omega

/-- **Non-vacuity of Lemma 11.** -/
theorem lemma11_witness : rowT.c 0 + rowU.c 0 = rowT.c 1 + rowU.c 1 ∧ rowT.c 1 + rowU.c 1 = rowT.c 2 + rowU.c 2 := by
  refine lemma11 (v := vthird) (fun l => by simp [vthird]) (by simp [vthird]; norm_num) S0 S0_min rowT rowU (le_refl _) ?_ ?_ ?_
  · intro l
    fin_cases l <;> simp [rowT, rowU]
  · exact ⟨2, by simp [rowT], by simp [rowU]⟩
  · simp [D3, rowT, rowU]

noncomputable def a2 : Fin 2 → ℝ := ![1 / 3, 2 / 3]

def rowR1 : Row := ⟨![0, 2, 1], 1⟩
def rowR2 : Row := ⟨![4, 2, 0], 2⟩

/-- A system for the corner values `1/3, 2/3` and `x = y = z = 1/3` (corners `(0,0,1)`, `(0,0,2)`, interior rows `(0,2,1)`, `(4,2,0)`; column sums 4). -/
noncomputable def S1 : MSys 2 a2 vthird where
  cc := ![![0, 0, 1], ![0, 0, 2]]
  rows := {rowR1, rowR2}
  hc := by
    intro i
    fin_cases i
    · left; simp [a2, vthird, Fin.sum_univ_three]
    · left; simp [a2, vthird, Fin.sum_univ_three]; norm_num
  hrows := by
    intro t ht
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · refine ⟨?_, Or.inl rfl⟩
      simp [Row.sum, rowR1, vthird, Fin.sum_univ_three]; norm_num
    · refine ⟨?_, Or.inr rfl⟩
      simp [Row.sum, rowR2, vthird, Fin.sum_univ_three]; norm_num
  hcol := by
    intro l
    fin_cases l <;> simp [rowR1, rowR2, Fin.sum_univ_two]
  hiv := by
    intro l l' hll
    right
    refine ⟨rowR1, by simp, ?_⟩
    fin_cases l <;> fin_cases l' <;> simp at hll <;> simp [rowR1]

/-- **Non-vacuity of Lemma 9**: the hypotheses hold for `n = 2`, `a = (1/3, 2/3)` and `S9 2 a2` is non-empty. -/
theorem lemma9_witness : (∀ i, 0 < a2 i ∧ a2 i < 2 ∧ a2 i ≠ 1) ∧ ∑ i, a2 i < (2 : ℕ) ∧ vthird ∈ S9 2 a2 := by
  refine ⟨?_, ?_, ?_, ?_, ⟨S1⟩⟩
  · intro i; fin_cases i <;> simp [a2] <;> norm_num
  · simp [a2, Fin.sum_univ_two]; norm_num
  · intro l; simp [vthird]
  · simp [vthird]; norm_num

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.lemma9_witness
#print axioms Erdos634.Draft.LaczFormal4.S0_min
#print axioms Erdos634.Draft.LaczFormal4.lemma11_witness
