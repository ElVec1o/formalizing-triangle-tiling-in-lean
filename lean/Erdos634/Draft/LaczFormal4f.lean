-- Draft/LaczFormal4f.lean -- Laczkovich, DCG 19 (1998), Sect. 3: the SYSTEM of vertex equations (1)-(4) with the property (iv) and its MINIMALITY in N, as a framework for Lemmas 11, 12, 13.
--   `MSys n a v` : corner rows `cc i : Fin 3 -> N` (i < n) with  sum_l cc i l v_l = a_i or a_i - 1  (condition (i')), interior rows (a multiset of `Row`, coefficients `c : Fin 3 -> N`, right side b in {1,2}) (ii),
--                  equal column sums (iii) and (iv) (for l != l' some row has c l != c l').  Coordinates are Fin 3 (x,y,z) = v 0, v 1, v 2, so symmetries are plain index changes.
--   `MSys.replace` : replace a sub-multiset `old` of interior rows by `new` lowering every column sum by the same d; if (iv) survives, N drops by d  (the printed "the value of N is reduced").
--   `min_zero`     : in a system of minimal N every interior row has a zero coefficient (printed: "min(p_i,q_i,r_i) = 0 for every i", interior half).
-- Pure arithmetic / multiset bookkeeping, no geometry.  NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Lemma 9 proof, Lemmas 10-13), Beeson, Beeson-Zhang.
import Mathlib

open scoped BigOperators Classical

namespace Erdos634.Draft.LaczFormal4

structure Row where
  c : Fin 3 → ℕ
  b : ℕ

def Row.sum (v : Fin 3 → ℝ) (t : Row) : ℝ := ∑ l, (t.c l : ℝ) * v l

structure MSys (n : ℕ) (a : Fin n → ℝ) (v : Fin 3 → ℝ) where
  cc : Fin n → Fin 3 → ℕ
  rows : Multiset Row
  hc : ∀ i, ∑ l, (cc i l : ℝ) * v l = a i ∨ ∑ l, (cc i l : ℝ) * v l = a i - 1
  hrows : ∀ t ∈ rows, t.sum v = t.b ∧ (t.b = 1 ∨ t.b = 2)
  hcol : ∀ l, ∑ i, cc i l + (rows.map (fun t => t.c l)).sum = ∑ i, cc i 0 + (rows.map (fun t => t.c 0)).sum
  hiv : ∀ l l', l ≠ l' → (∃ i, cc i l ≠ cc i l') ∨ ∃ t ∈ rows, t.c l ≠ t.c l'

namespace MSys

variable {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ}

/-- N = total number of angles of each type. -/
def N (S : MSys n a v) : ℕ := ∑ i, S.cc i 0 + (S.rows.map (fun t => t.c 0)).sum

theorem col_eq (S : MSys n a v) (l : Fin 3) : ∑ i, S.cc i l + (S.rows.map (fun t => t.c l)).sum = S.N := S.hcol l

/-- Minimality of N among all systems for the same corner data and the same `x, y, z`. -/
def IsMin (S : MSys n a v) : Prop := ∀ S' : MSys n a v, S.N ≤ S'.N

theorem replace (S : MSys n a v) (old new : Multiset Row) (hold : old ≤ S.rows)
    (hnew : ∀ t ∈ new, t.sum v = t.b ∧ (t.b = 1 ∨ t.b = 2)) (d : ℕ)
    (hd : ∀ l, (old.map (fun t => t.c l)).sum = (new.map (fun t => t.c l)).sum + d)
    (hiv : ∀ l l', l ≠ l' → (∃ i, S.cc i l ≠ S.cc i l') ∨ ∃ t ∈ (S.rows - old) + new, t.c l ≠ t.c l') :
    ∃ S' : MSys n a v, S'.N + d = S.N := by
  have hsplit : ∀ l, (S.rows.map (fun t => t.c l)).sum = ((S.rows - old).map (fun t => t.c l)).sum + (old.map (fun t => t.c l)).sum := by
    intro l
    conv_lhs => rw [← tsub_add_cancel_of_le hold]
    simp [Multiset.map_add, Multiset.sum_add]
  refine ⟨{ cc := S.cc, rows := (S.rows - old) + new, hc := S.hc, hrows := ?_, hcol := ?_, hiv := hiv }, ?_⟩
  · intro t ht
    rcases Multiset.mem_add.1 ht with h | h
    · exact S.hrows t (Multiset.mem_of_le (tsub_le_self) h)
    · exact hnew t h
  · intro l
    have h1 := S.hcol l
    have h2 := S.hcol 0
    have e1 := hsplit l
    have e0 := hsplit 0
    have d1 := hd l
    have d0 := hd 0
    simp only [Multiset.map_add, Multiset.sum_add]
    omega
  · have e0 := hsplit 0
    have d0 := hd 0
    show (∑ i, S.cc i 0 + (((S.rows - old) + new).map (fun t => t.c 0)).sum) + d = ∑ i, S.cc i 0 + (S.rows.map (fun t => t.c 0)).sum
    simp only [Multiset.map_add, Multiset.sum_add]
    omega

/-- A system of minimal `N` has no replacement lowering `N` (`d > 0`). -/
theorem not_replace_of_min (S : MSys n a v) (hmin : S.IsMin) (old new : Multiset Row) (hold : old ≤ S.rows)
    (hnew : ∀ t ∈ new, t.sum v = t.b ∧ (t.b = 1 ∨ t.b = 2)) (d : ℕ) (hdpos : 0 < d)
    (hd : ∀ l, (old.map (fun t => t.c l)).sum = (new.map (fun t => t.c l)).sum + d)
    (hiv : ∀ l l', l ≠ l' → (∃ i, S.cc i l ≠ S.cc i l') ∨ ∃ t ∈ (S.rows - old) + new, t.c l ≠ t.c l') : False := by
  obtain ⟨S', hS'⟩ := S.replace old new hold hnew d hd hiv
  have := hmin S'
  omega

end MSys

/-- In a system of minimal `N` (coordinates positive with sum 1) every interior row has a zero coefficient. -/
theorem min_zero {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ} (hv : ∀ l, 0 < v l) (hs : v 0 + v 1 + v 2 = 1)
    (S : MSys n a v) (hmin : S.IsMin) (t : Row) (ht : t ∈ S.rows) : t.c 0 = 0 ∨ t.c 1 = 0 ∨ t.c 2 = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h0, h1, h2⟩ := hcon
  have hpos : ∀ l, 1 ≤ t.c l := fun l => by fin_cases l <;> simp <;> omega
  obtain ⟨hteq, hb⟩ := S.hrows t ht
  have hold : ({t} : Multiset Row) ≤ S.rows := Multiset.singleton_le.2 ht
  have hsub : S.rows - {t} = S.rows.erase t := by simp [Multiset.sub_singleton]
  unfold Row.sum at hteq
  rw [Fin.sum_univ_three] at hteq
  have c0 : (1 : ℝ) ≤ t.c 0 := by exact_mod_cast hpos 0
  have c1 : (1 : ℝ) ≤ t.c 1 := by exact_mod_cast hpos 1
  have c2 : (1 : ℝ) ≤ t.c 2 := by exact_mod_cast hpos 2
  have m0 := mul_le_mul_of_nonneg_right c0 (hv 0).le
  have m1 := mul_le_mul_of_nonneg_right c1 (hv 1).le
  have m2 := mul_le_mul_of_nonneg_right c2 (hv 2).le
  rcases hb with hb | hb
  · -- b = 1: the row is (1,1,1); delete it.
    rw [hb] at hteq
    have e0 : (t.c 0 : ℝ) * v 0 = v 0 := by
      have : (t.c 0 : ℝ) * v 0 ≤ v 0 := by push_cast at hteq; linarith
      linarith
    have e1 : (t.c 1 : ℝ) * v 1 = v 1 := by
      have : (t.c 1 : ℝ) * v 1 ≤ v 1 := by push_cast at hteq; linarith
      linarith
    have e2 : (t.c 2 : ℝ) * v 2 = v 2 := by
      have : (t.c 2 : ℝ) * v 2 ≤ v 2 := by push_cast at hteq; linarith
      linarith
    have k0 : t.c 0 = 1 := by
      have : (t.c 0 : ℝ) = 1 := by
        have := (hv 0).ne'
        field_simp at e0 ⊢
        nlinarith [e0, hv 0]
      exact_mod_cast this
    have k1 : t.c 1 = 1 := by
      have : (t.c 1 : ℝ) = 1 := by
        have := (hv 1).ne'
        nlinarith [e1, hv 1]
      exact_mod_cast this
    have k2 : t.c 2 = 1 := by
      have : (t.c 2 : ℝ) = 1 := by
        have := (hv 2).ne'
        nlinarith [e2, hv 2]
      exact_mod_cast this
    refine S.not_replace_of_min hmin {t} 0 hold (by simp) 1 (by norm_num) ?_ ?_
    · intro l; fin_cases l <;> simp [k0, k1, k2]
    · intro l l' hll
      rw [hsub]
      rcases S.hiv l l' hll with h | ⟨t', ht', hne⟩
      · exact Or.inl h
      · right
        refine ⟨t', ?_, hne⟩
        have : t' ≠ t := by
          rintro rfl
          fin_cases l <;> fin_cases l' <;> simp_all
        simp [Multiset.mem_erase_of_ne this, ht']
  · -- b = 2: replace by the row (c - 1) with b = 1.
    set t' : Row := ⟨fun l => t.c l - 1, 1⟩ with ht'
    refine S.not_replace_of_min hmin {t} {t'} hold ?_ 1 (by norm_num) ?_ ?_
    · intro u hu
      rw [Multiset.mem_singleton] at hu
      subst hu
      refine ⟨?_, Or.inl rfl⟩
      unfold Row.sum
      simp only [Fin.sum_univ_three]
      have q0 : ((t.c 0 - 1 : ℕ) : ℝ) = t.c 0 - 1 := by push_cast [Nat.cast_sub (hpos 0)]; ring
      have q1 : ((t.c 1 - 1 : ℕ) : ℝ) = t.c 1 - 1 := by push_cast [Nat.cast_sub (hpos 1)]; ring
      have q2 : ((t.c 2 - 1 : ℕ) : ℝ) = t.c 2 - 1 := by push_cast [Nat.cast_sub (hpos 2)]; ring
      change ((t.c 0 - 1 : ℕ) : ℝ) * v 0 + ((t.c 1 - 1 : ℕ) : ℝ) * v 1 + ((t.c 2 - 1 : ℕ) : ℝ) * v 2 = ((1 : ℕ) : ℝ)
      rw [q0, q1, q2]
      rw [hb] at hteq
      push_cast at hteq ⊢
      linarith
    · intro l
      have := hpos l
      simp [ht']
      omega
    · intro l l' hll
      rw [hsub]
      rcases S.hiv l l' hll with h | ⟨u, hu, hne⟩
      · exact Or.inl h
      · right
        by_cases hut : u = t
        · subst hut
          refine ⟨t', by simp, ?_⟩
          simp only [ht']
          have := hpos l; have := hpos l'
          omega
        · exact ⟨u, by simp [Multiset.mem_erase_of_ne hut, hu], hne⟩

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.min_zero
