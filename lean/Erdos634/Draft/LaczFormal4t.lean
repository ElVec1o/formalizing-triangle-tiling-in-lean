-- Draft/LaczFormal4t.lean -- Laczkovich, DCG 19 (1998), LEMMA 9 / Lemma 10 in the `MSys` framework: from a system of minimal N to a PAIR of rows with D_ij != 0.
--   `min_zero_corner` : in a minimal system every corner row has a zero coefficient (needs a_i != 1, a_i < 2: the printed "if min(p_i,q_i,r_i) > 0 and i <= n then ... a_i > 1 ... replace by (p_i-1, q_i-1, r_i-1)").
--   `exists_min`      : a system exists => one of minimal N exists.
--   `exists_detpair`  : minimal system, a_i in (0,2), a_i != 1, sum a_i < n  ==>  two rows (corner or interior, coefficients <= N, each with a zero, values among a_i, a_i - 1, 1, 2)
--                       with D != 0.  Via `Good`/`lemma10_min` (LaczFormal32b) on the index type  Fin n + Fin |rows|.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Lemmas 9, 10), Beeson, Beeson-Zhang.
import Erdos634.Draft.LaczFormal4s
import Erdos634.Draft.LaczFormal32b

open scoped BigOperators Classical

namespace Erdos634.Draft.LaczFormal4

set_option maxHeartbeats 6400000

theorem sum_list_get {α : Type*} (L : List α) (f : α → ℕ) : ∑ k : Fin L.length, f (L.get k) = (L.map f).sum := by simp

theorem min_zero_corner {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ} (hv : ∀ l, 0 < v l) (hs : v 0 + v 1 + v 2 = 1)
    (haC : ∀ i, 0 < a i ∧ a i < 2 ∧ a i ≠ 1) (S : MSys n a v) (hmin : S.IsMin) (i : Fin n) :
    S.cc i 0 = 0 ∨ S.cc i 1 = 0 ∨ S.cc i 2 = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h0, h1, h2⟩ := hcon
  have hpos : ∀ l, 1 ≤ S.cc i l := fun l => by fin_cases l <;> simp <;> omega
  have hval : ∑ l, (S.cc i l : ℝ) * v l = a i := by
    have c0 : (1 : ℝ) ≤ S.cc i 0 := by exact_mod_cast hpos 0
    have c1 : (1 : ℝ) ≤ S.cc i 1 := by exact_mod_cast hpos 1
    have c2 : (1 : ℝ) ≤ S.cc i 2 := by exact_mod_cast hpos 2
    have m0 := mul_le_mul_of_nonneg_right c0 (hv 0).le
    have m1 := mul_le_mul_of_nonneg_right c1 (hv 1).le
    have m2 := mul_le_mul_of_nonneg_right c2 (hv 2).le
    rw [Fin.sum_univ_three]
    rcases S.hc i with h | h
    · rw [Fin.sum_univ_three] at h; exact h
    · rw [Fin.sum_univ_three] at h
      have := (haC i).2.1
      linarith
  have ha1 : 1 < a i := by
    have c0 : (1 : ℝ) ≤ S.cc i 0 := by exact_mod_cast hpos 0
    have c1 : (1 : ℝ) ≤ S.cc i 1 := by exact_mod_cast hpos 1
    have c2 : (1 : ℝ) ≤ S.cc i 2 := by exact_mod_cast hpos 2
    have m0 := mul_le_mul_of_nonneg_right c0 (hv 0).le
    have m1 := mul_le_mul_of_nonneg_right c1 (hv 1).le
    have m2 := mul_le_mul_of_nonneg_right c2 (hv 2).le
    rw [Fin.sum_univ_three] at hval
    have : 1 ≤ a i := by linarith
    exact lt_of_le_of_ne this (haC i).2.2.symm
  let cc' : Fin n → Fin 3 → ℕ := fun j l => if j = i then S.cc j l - 1 else S.cc j l
  have hcol' : ∀ l, ∑ j, cc' j l + 1 = ∑ j, S.cc j l := by
    intro l
    have e1 : ∑ j, S.cc j l = S.cc i l + ∑ j ∈ Finset.univ.erase i, S.cc j l := (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have e2 : ∑ j, cc' j l = cc' i l + ∑ j ∈ Finset.univ.erase i, cc' j l := (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have e3 : ∑ j ∈ Finset.univ.erase i, cc' j l = ∑ j ∈ Finset.univ.erase i, S.cc j l :=
      Finset.sum_congr rfl (fun j hj => by simp [cc', Finset.ne_of_mem_erase hj])
    have e4 : cc' i l = S.cc i l - 1 := by simp [cc']
    have := hpos l
    omega
  let S' : MSys n a v :=
    { cc := cc', rows := S.rows
      hc := by
        intro j
        by_cases hj : j = i
        · subst hj
          right
          have e : ∀ l, ((cc' j l : ℕ) : ℝ) = (S.cc j l : ℝ) - 1 := fun l => by
            simp [cc']; push_cast [Nat.cast_sub (hpos l)]; ring
          simp only [e]
          rw [Fin.sum_univ_three] at hval ⊢
          nlinarith
        · have e : ∀ l, cc' j l = S.cc j l := fun l => by simp [cc', hj]
          simp only [e]
          exact S.hc j
      hrows := S.hrows
      hcol := by
        intro l
        have h1 := S.hcol l
        have h2 := hcol' l
        have h3 := hcol' 0
        omega
      hiv := by
        intro l l' hll
        rcases S.hiv l l' hll with ⟨j, hj⟩ | h
        · left
          refine ⟨j, ?_⟩
          by_cases hji : j = i
          · subst hji
            simp only [cc', if_true]
            have := hpos l; have := hpos l'
            omega
          · simp only [cc', hji, if_false]; exact hj
        · right; exact h }
  have := hmin S'
  have hN' : S'.N + 1 = S.N := by
    show ∑ j, cc' j 0 + (S.rows.map (fun t => t.c 0)).sum + 1 = ∑ j, S.cc j 0 + (S.rows.map (fun t => t.c 0)).sum
    have := hcol' 0
    omega
  omega

theorem exists_min {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ} (h : Nonempty (MSys n a v)) : ∃ S : MSys n a v, S.IsMin := by
  have hex : ∃ k, ∃ S : MSys n a v, S.N = k := by
    obtain ⟨S⟩ := h
    exact ⟨_, S, rfl⟩
  obtain ⟨S, hS⟩ := Nat.find_spec hex
  refine ⟨S, fun S' => ?_⟩
  rw [hS]
  exact Nat.find_min' hex ⟨S', rfl⟩

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.min_zero_corner
#print axioms Erdos634.Draft.LaczFormal4.exists_min
