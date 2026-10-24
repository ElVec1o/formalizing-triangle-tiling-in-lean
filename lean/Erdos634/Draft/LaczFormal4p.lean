-- Draft/LaczFormal4p.lean -- Laczkovich, DCG 19 (1998), LEMMA 13, case z > 2/3: `lemma13_a`  (see `LaczFormal4o` for the tools).
--   x,y,z > 0, x+y+z = 1, z > 2/3, S minimal, N > 120 n, n >= 1  ==>  x, y, z rational with a common denominator <= 64.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Lemma 13), Beeson, Beeson-Zhang.
import Erdos634.Draft.LaczFormal4o

open scoped BigOperators Classical

namespace Erdos634.Draft.LaczFormal4

set_option maxHeartbeats 6400000

theorem lemma13_a {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ} (hv : ∀ l, 0 < v l) (hs : v 0 + v 1 + v 2 = 1) (hcor : ∀ i, a i < 2)
    (S : MSys n a v) (hmin : S.IsMin) (hn : 0 < n) (hN : 120 * n < S.N) (a0 a1 a2 : Fin 3) (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2)
    (hz : 2 / 3 < v a2) : ∃ d : ℕ, 0 < d ∧ d ≤ 64 ∧ TriDen v d := by
  have hs' : v a0 + v a1 + v a2 = 1 := by rw [← sum3' v a0 a1 a2 h01 h02 h12, Fin.sum_univ_three]; exact hs
  have hX := hv a0
  have hY := hv a1
  have hZ := hv a2
  -- r <= 2 everywhere
  have hr2row : ∀ w ∈ S.rows, w.c a2 ≤ 2 := by
    intro w hw
    have h := row_mul_le hv S a2 w hw
    have : (w.c a2 : ℝ) < 3 := by nlinarith [(Nat.cast_nonneg (w.c a2) : (0 : ℝ) ≤ w.c a2)]
    have : w.c a2 < 3 := by exact_mod_cast this
    omega
  have hr2cor : ∀ i, S.cc i a2 ≤ 2 := by
    intro i
    have h := cor_mul_le hv hcor S a2 i
    have : (S.cc i a2 : ℝ) < 3 := by nlinarith [(Nat.cast_nonneg (S.cc i a2) : (0 : ℝ) ≤ S.cc i a2)]
    have : S.cc i a2 < 3 := by exact_mod_cast this
    omega
  -- every row with r > 0 has p > 0 or q > 0
  have hcov : ∀ w ∈ S.rows, 0 < w.c a2 → 0 < w.c a0 ∨ 0 < w.c a1 := by
    intro w hw hr
    by_contra hcon
    push Not at hcon
    obtain ⟨hp0, hq0⟩ := hcon
    have hp0' : w.c a0 = 0 := by omega
    have hq0' : w.c a1 = 0 := by omega
    obtain ⟨hweq, hb⟩ := S.hrows w hw
    unfold Row.sum at hweq
    rw [sum3' (fun l => (w.c l : ℝ) * v l) a0 a1 a2 h01 h02 h12, hp0', hq0'] at hweq
    simp only [Nat.cast_zero, zero_mul, zero_add] at hweq
    have hr2 := hr2row w hw
    have hcases : w.c a2 = 1 ∨ w.c a2 = 2 := by omega
    rcases hcases with h | h <;> rw [h] at hweq <;> push_cast at hweq <;> rcases hb with hb | hb <;> rw [hb] at hweq <;>
      push_cast at hweq <;> nlinarith
  have hp32 : ∀ w ∈ S.rows, 0 < w.c a0 → 0 < w.c a2 → 3 * w.c a2 ≤ 2 * w.c a0 := by
    intro w hw hp hr
    have hz1 : w.c a1 = 0 := zero_third hv hs S hmin w hw a0 a2 a1 h02 h01 h12.symm hp hr
    exact p32 hv S a0 a1 a2 h01 h02 h12 hs' hz w hw hp hr hz1 (hr2row w hw)
  have hq32 : ∀ w ∈ S.rows, 0 < w.c a1 → 0 < w.c a2 → 3 * w.c a2 ≤ 2 * w.c a1 := by
    intro w hw hp hr
    have hz1 : w.c a0 = 0 := zero_third hv hs S hmin w hw a1 a2 a0 h12 h01.symm h02.symm hp hr
    exact p32 hv S a1 a0 a2 h01.symm h12 h02 (by linarith) hz w hw hp hr hz1 (hr2row w hw)
  -- column totals
  have cP := S.col_eq a0
  have cQ := S.col_eq a1
  have cR := S.col_eq a2
  have hcR : ∑ i, S.cc i a2 ≤ n * 2 := corner_sum_le S a2 2 hr2cor
  -- the two families
  set R1 : Multiset Row := S.rows.filter (fun w => 0 < w.c a0 ∧ 0 < w.c a2) with hR1
  set R2 : Multiset Row := S.rows.filter (fun w => 0 < w.c a1 ∧ 0 < w.c a2) with hR2
  have hSR : (S.rows.map (fun w => w.c a2)).sum ≤ (R1.map (fun w => w.c a2)).sum + (R2.map (fun w => w.c a2)).sum := by
    rw [hR1, hR2, ← sum_ite_eq, ← sum_ite_eq, ← Multiset.sum_map_add]
    refine Multiset.sum_map_le_sum_map _ _ (fun w hw => ?_)
    by_cases hr : 0 < w.c a2
    · rcases hcov w hw hr with h | h
      · have : (0 < w.c a0 ∧ 0 < w.c a2) := ⟨h, hr⟩
        simp [this]
      · have : (0 < w.c a1 ∧ 0 < w.c a2) := ⟨h, hr⟩
        simp [this]
    · have : w.c a2 = 0 := by omega
      simp [this]
  have h3R1 : 3 * (R1.map (fun w => w.c a2)).sum ≤ 2 * (R1.map (fun w => w.c a0)).sum := by
    rw [← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_left]
    refine Multiset.sum_map_le_sum_map _ _ (fun w hw => ?_)
    rw [hR1, Multiset.mem_filter] at hw
    exact hp32 w hw.1 hw.2.1 hw.2.2
  have h3R2 : 3 * (R2.map (fun w => w.c a2)).sum ≤ 2 * (R2.map (fun w => w.c a1)).sum := by
    rw [← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_left]
    refine Multiset.sum_map_le_sum_map _ _ (fun w hw => ?_)
    rw [hR2, Multiset.mem_filter] at hw
    exact hq32 w hw.1 hw.2.1 hw.2.2
  have hP1 : (R1.map (fun w => w.c a0)).sum ≤ (S.rows.map (fun w => w.c a0)).sum := sum_filter_le _ _ _
  have hQ2 : (R2.map (fun w => w.c a1)).sum ≤ (S.rows.map (fun w => w.c a1)).sum := sum_filter_le _ _ _
  have hR1big : S.N < 4 * (R1.map (fun w => w.c a2)).sum := by omega
  have hR2big : S.N < 4 * (R2.map (fun w => w.c a2)).sum := by omega
  -- an index in R1 with p <= 8, one in R2 with q <= 8
  obtain ⟨t, ht, htp8⟩ := exists_small R1 (fun w => w.c a2) (fun w => w.c a0) 2 8 S.N
    (fun w hw => hr2row w (Multiset.mem_of_le (Multiset.filter_le _ _) hw)) (by omega) (by omega)
  obtain ⟨u, hu, huq8⟩ := exists_small R2 (fun w => w.c a2) (fun w => w.c a1) 2 8 S.N
    (fun w hw => hr2row w (Multiset.mem_of_le (Multiset.filter_le _ _) hw)) (by omega) (by omega)
  rw [hR1, Multiset.mem_filter] at ht
  rw [hR2, Multiset.mem_filter] at hu
  obtain ⟨htm, htp, htr⟩ := ht
  obtain ⟨hum, huq, hur⟩ := hu
  have ht1 : t.c a1 = 0 := zero_third hv hs S hmin t htm a0 a2 a1 h02 h01 h12.symm htp htr
  have hu0 : u.c a0 = 0 := zero_third hv hs S hmin u hum a1 a2 a0 h12 h01.symm h02.symm huq hur
  have hne : t ≠ u := by
    rintro rfl
    omega
  have htu : ({t, u} : Multiset Row) ≤ S.rows := pair_le htm hum hne
  have h1 : ∀ l, 0 < t.c l ∨ 0 < u.c l := by
    intro l
    rcases cases3' a0 a1 a2 l h01 h02 h12 with rfl | rfl | rfl
    · exact Or.inl htp
    · exact Or.inr huq
    · exact Or.inl htr
  obtain ⟨d, hd0, hdle, hden⟩ := lemma12 hv hs hcor S hmin (by omega) t u htu h1
  refine ⟨d, hd0, ?_, hden⟩
  have hDb : (D3 t u).natAbs ≤ 64 := by
    have e1 : (t.c a2 : ℤ) * u.c a1 ≤ 16 := by exact_mod_cast (Nat.mul_le_mul (hr2row t htm) huq8)
    have e2 : (t.c a0 : ℤ) * u.c a2 ≤ 16 := by exact_mod_cast (Nat.mul_le_mul htp8 (hr2row u hum))
    have e3 : (t.c a0 : ℤ) * u.c a1 ≤ 64 := by exact_mod_cast (Nat.mul_le_mul htp8 huq8)
    have f1 : (0 : ℤ) ≤ (t.c a2 : ℤ) * u.c a1 := by positivity
    have f2 : (0 : ℤ) ≤ (t.c a0 : ℤ) * u.c a2 := by positivity
    have f3 : (0 : ℤ) ≤ (t.c a0 : ℤ) * u.c a1 := by positivity
    rcases D3_abs_norm t u a0 a1 a2 h01 h02 h12 ht1 hu0 with h | h <;> rw [h] <;>
    · generalize (t.c a2 : ℤ) * u.c a1 = A at *
      generalize (t.c a0 : ℤ) * u.c a2 = B at *
      generalize (t.c a0 : ℤ) * u.c a1 = C at *
      omega
  omega

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.lemma13_a
