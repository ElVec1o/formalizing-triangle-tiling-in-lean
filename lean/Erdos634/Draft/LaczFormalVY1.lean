-- Draft/LaczFormalVY1.lean -- Lemma 11 (Laczkovich DCG 19 (1998)) hypothesis-block witness WITH a corner (n = 1).
--   n = 1, a = 1 (so the corner uses the `a - 1 = 0` branch of `hc`: cc = (0,0,0)), v = (1/3,1/3,1/3), rows t = (2,0,1), u = (0,2,1), b = 1.
--   N = 2 is minimal over ALL systems with this corner datum (proved, N <= 1 impossible), D_tu = 0, every coordinate used, coordinate 2 used by both.
--   HONEST LIMITS: the corner is DEGENERATE (a = 1, zero angle-vector); a brute-force search (Python, N <= 5, uniform v, ~15 corner data a_i in {1/3,2/3,1,4/3,5/3,2}
--   incl. up to 4 corners) found NO witness with all a_i != 1: those minimal systems have <= 1 row or no D = 0 pair. Non-uniform v NOT searched.
--   Lemma 10 branches (off-corner, a_k > 1) NOT exercised here; only the `c = a - 1` branch of the MSys corner hypothesis is.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Lemma 11), Beeson, Beeson-Zhang.
import Erdos634.Draft.LaczFormal4x

open scoped BigOperators Classical

namespace Erdos634.Draft.LaczFormal4

noncomputable def a1 : Fin 1 → ℝ := fun _ => 1

noncomputable def W : MSys 1 a1 vthird where
  cc := fun _ => ![0, 0, 0]
  rows := {rowT, rowU}
  hc := by
    intro i
    right
    simp [a1, vthird, Fin.sum_univ_three]
  hrows := S0.hrows
  hcol := by
    intro l
    fin_cases l <;> simp [rowT, rowU]
  hiv := by
    intro l l' hll
    right
    fin_cases l <;> fin_cases l' <;> simp at hll <;> simp [rowT, rowU]
    all_goals first | exact ⟨rowT, by simp, by simp [rowT]⟩ | exact ⟨rowU, by simp, by simp [rowU]⟩ | skip

theorem W_N : W.N = 2 := by
  simp [MSys.N, W, rowT, rowU]

theorem W_min : W.IsMin := by
  intro S'
  rw [W_N]
  by_contra hlt
  push Not at hlt
  have hN : S'.N ≤ 1 := by omega
  have hle : ∀ t ∈ S'.rows, ∀ l, t.c l ≤ S'.N := by
    intro t ht l
    have h := S'.col_eq l
    have h2 := Multiset.le_sum_of_mem (m := S'.rows.map (fun w => w.c l)) (a := t.c l) (Multiset.mem_map.2 ⟨t, ht, rfl⟩)
    omega
  have hall : ∀ t ∈ S'.rows, ∀ l, t.c l = 1 := by
    intro t ht
    obtain ⟨hteq, hb⟩ := S'.hrows t ht
    have hb1 : (1 : ℝ) ≤ t.b := by rcases hb with h | h <;> simp [h]
    unfold Row.sum at hteq
    rw [Fin.sum_univ_three] at hteq
    simp only [vthird] at hteq
    have h3 : (3 : ℝ) ≤ (t.c 0 : ℝ) + t.c 1 + t.c 2 := by linarith
    have h3' : 3 ≤ t.c 0 + t.c 1 + t.c 2 := by exact_mod_cast h3
    have h0 := hle t ht 0
    have h1 := hle t ht 1
    have h2 := hle t ht 2
    intro l
    fin_cases l <;> simp <;> omega
  have hcc : ∀ l l', S'.cc 0 l = S'.cc 0 l' := by
    intro l l'
    by_cases hex : ∃ t, t ∈ S'.rows
    · obtain ⟨t0, ht0⟩ := hex
      have hx : ∀ l, S'.cc 0 l = 0 := by
        intro l
        have h := S'.col_eq l
        have h2 := Multiset.le_sum_of_mem (m := S'.rows.map (fun w => w.c l)) (a := t0.c l) (Multiset.mem_map.2 ⟨t0, ht0, rfl⟩)
        have h3 := hall t0 ht0 l
        simp only [Fin.sum_univ_one] at h
        omega
      rw [hx l, hx l']
    · have hz : S'.rows = 0 := Multiset.eq_zero_of_forall_notMem (fun t ht => hex ⟨t, ht⟩)
      have hx : ∀ l, S'.cc 0 l = S'.N := by
        intro l
        have h := S'.col_eq l
        simp only [Fin.sum_univ_one, hz] at h
        simpa using h
      rw [hx l, hx l']
  rcases S'.hiv 0 1 (by decide) with ⟨i, hi⟩ | ⟨t, ht, hne⟩
  · rw [Subsingleton.elim i 0] at hi
    exact hi (hcc 0 1)
  · exact hne (by rw [hall t ht 0, hall t ht 1])

/-- **Lemma 11 hypothesis block with a corner (n = 1, degenerate a = 1).** -/
theorem lemma11_witness_corner : rowT.c 0 + rowU.c 0 = rowT.c 1 + rowU.c 1 ∧ rowT.c 1 + rowU.c 1 = rowT.c 2 + rowU.c 2 := by
  refine lemma11 (v := vthird) (fun l => by simp [vthird]) (by simp [vthird]; norm_num) W W_min rowT rowU (le_refl _) ?_ ?_ ?_
  · intro l
    fin_cases l <;> simp [rowT, rowU]
  · exact ⟨2, by simp [rowT], by simp [rowU]⟩
  · simp [D3, rowT, rowU]

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.W_min
#print axioms Erdos634.Draft.LaczFormal4.lemma11_witness_corner
