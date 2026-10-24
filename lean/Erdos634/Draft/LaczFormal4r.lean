-- Draft/LaczFormal4r.lean -- Laczkovich, DCG 19 (1998), LEMMA 13, case 1/3 < z <= 2/3, x <= y: `lemma13_b`  (tools: `LaczFormal4o`, `LaczFormal4q`).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Lemma 13), Beeson, Beeson-Zhang.
import Erdos634.Draft.LaczFormal4q

open scoped BigOperators Classical

namespace Erdos634.Draft.LaczFormal4

set_option maxHeartbeats 12800000

theorem lemma13_b {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ} (hv : ∀ l, 0 < v l) (hs : v 0 + v 1 + v 2 = 1) (hcor : ∀ i, a i < 2)
    (S : MSys n a v) (hmin : S.IsMin) (hn : 0 < n) (hN : 120 * n < S.N) (a0 a1 a2 : Fin 3) (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2)
    (hxy : v a0 ≤ v a1) (hz1 : 1 / 3 < v a2) (hz2 : v a2 ≤ 2 / 3) :
    ∀ l, ∃ d : ℕ, 0 < d ∧ d ≤ 2100 ∧ Den (v l) d := by
  have hs' : v a0 + v a1 + v a2 = 1 := by rw [← sum3' v a0 a1 a2 h01 h02 h12, Fin.sum_univ_three]; exact hs
  have hX := hv a0
  have hY := hv a1
  have hZ := hv a2
  have hY6 : 1 / (6 : ℝ) ≤ v a1 := by linarith
  have hxlt : v a0 < 1 / 3 := by linarith
  -- bounds
  have hr5row : ∀ w ∈ S.rows, w.c a2 ≤ 5 := fun w hw => by
    have := coord_lt_row hv S a2 3 (by norm_num) (by simpa using hz1) w hw
    omega
  have hr5cor : ∀ i, S.cc i a2 ≤ 5 := fun i => by
    have := coord_lt_corner hv hcor S a2 3 (by norm_num) (by simpa using hz1) i
    omega
  have hq12row : ∀ w ∈ S.rows, w.c a1 ≤ 12 := fun w hw => by
    have := coord_le_row hv S a1 6 (by norm_num) (by simpa using hY6) w hw
    omega
  have hq12cor : ∀ i, S.cc i a1 ≤ 12 := fun i => by
    have := coord_le_corner hv hcor S a1 6 (by norm_num) (by simpa using hY6) i
    omega
  have cP := S.col_eq a0
  have cQ := S.col_eq a1
  have cR := S.col_eq a2
  have hcR : ∑ i, S.cc i a2 ≤ n * 5 := corner_sum_le S a2 5 hr5cor
  have hcQ : ∑ i, S.cc i a1 ≤ n * 12 := corner_sum_le S a1 12 hq12cor
  have hPle : (S.rows.map (fun w => w.c a0)).sum ≤ S.N := by omega
  -- an index j with q_j > 0, p_j <= 24
  have hj : ∃ j ∈ S.rows, 0 < j.c a1 ∧ j.c a0 ≤ 24 := by
    have hsp := sum_filter_pos S.rows (fun w => w.c a1)
    have hP2 : ((S.rows.filter (fun w => 0 < w.c a1)).map (fun w => w.c a0)).sum ≤ (S.rows.map (fun w => w.c a0)).sum := sum_filter_le _ _ _
    obtain ⟨j, hj, hjp⟩ := exists_small (S.rows.filter (fun w => 0 < w.c a1)) (fun w => w.c a1) (fun w => w.c a0) 12 24 S.N
      (fun w hw => hq12row w (Multiset.mem_of_le (Multiset.filter_le _ _) hw)) (by omega) (by omega)
    rw [Multiset.mem_filter] at hj
    exact ⟨j, hj.1, hj.2, hjp⟩
  have hl : ∃ l ∈ S.rows, 0 < l.c a2 ∧ l.c a0 ≤ 24 := by
    have hsp := sum_filter_pos S.rows (fun w => w.c a2)
    have hP2 : ((S.rows.filter (fun w => 0 < w.c a2)).map (fun w => w.c a0)).sum ≤ (S.rows.map (fun w => w.c a0)).sum := sum_filter_le _ _ _
    obtain ⟨l, hl, hlp⟩ := exists_small (S.rows.filter (fun w => 0 < w.c a2)) (fun w => w.c a2) (fun w => w.c a0) 5 24 S.N
      (fun w hw => hr5row w (Multiset.mem_of_le (Multiset.filter_le _ _) hw)) (by omega) (by omega)
    rw [Multiset.mem_filter] at hl
    exact ⟨l, hl.1, hl.2, hlp⟩
  obtain ⟨j, hjm, hjq, hjp⟩ := hj
  obtain ⟨ℓ, hℓm, hℓr, hℓp⟩ := hl
  -- final assembly helpers
  have fin_triden : ∀ d : ℕ, 0 < d → d ≤ 2100 → TriDen v d → ∀ l, ∃ d : ℕ, 0 < d ∧ d ≤ 2100 ∧ Den (v l) d :=
    fun d hd0 hd hden l => ⟨d, hd0, hd, hden l⟩
  by_cases hi : ∃ i ∈ S.rows, 0 < i.c a0 ∧ i.c a0 ≤ 120
  · obtain ⟨i, him, hip, hip120⟩ := hi
    -- pair bound
    have hDbound : ∀ t u : Row, t ∈ S.rows → u ∈ S.rows → t.c a0 ≤ 120 → u.c a0 ≤ 120 → (D3 t u).natAbs ≤ 2100 := by
      intro t u htm hum ht0 hu0
      have tq := hq12row t htm
      have uq := hq12row u hum
      have tr := hr5row t htm
      have ur := hr5row u hum
      have b1 : (t.c a1 : ℤ) * u.c a2 ≤ 60 := by exact_mod_cast (Nat.mul_le_mul tq ur : t.c a1 * u.c a2 ≤ 12 * 5)
      have b2 : (t.c a2 : ℤ) * u.c a1 ≤ 60 := by exact_mod_cast (Nat.mul_le_mul tr uq : t.c a2 * u.c a1 ≤ 5 * 12)
      have b3 : (t.c a0 : ℤ) * u.c a2 ≤ 600 := by exact_mod_cast (Nat.mul_le_mul ht0 ur : t.c a0 * u.c a2 ≤ 120 * 5)
      have b4 : (t.c a2 : ℤ) * u.c a0 ≤ 600 := by exact_mod_cast (Nat.mul_le_mul tr hu0 : t.c a2 * u.c a0 ≤ 5 * 120)
      have b5 : (t.c a0 : ℤ) * u.c a1 ≤ 1440 := by exact_mod_cast (Nat.mul_le_mul ht0 uq : t.c a0 * u.c a1 ≤ 120 * 12)
      have b6 : (t.c a1 : ℤ) * u.c a0 ≤ 1440 := by exact_mod_cast (Nat.mul_le_mul tq hu0 : t.c a1 * u.c a0 ≤ 12 * 120)
      have g1 : (0 : ℤ) ≤ (t.c a1 : ℤ) * u.c a2 := by positivity
      have g2 : (0 : ℤ) ≤ (t.c a2 : ℤ) * u.c a1 := by positivity
      have g3 : (0 : ℤ) ≤ (t.c a0 : ℤ) * u.c a2 := by positivity
      have g4 : (0 : ℤ) ≤ (t.c a2 : ℤ) * u.c a0 := by positivity
      have g5 : (0 : ℤ) ≤ (t.c a0 : ℤ) * u.c a1 := by positivity
      have g6 : (0 : ℤ) ≤ (t.c a1 : ℤ) * u.c a0 := by positivity
      rcases D3_perm t u a0 a1 a2 h01 h02 h12 with h | h <;> rw [h] <;> unfold dexp <;>
      · generalize (t.c a1 : ℤ) * u.c a2 = A1 at *
        generalize (t.c a2 : ℤ) * u.c a1 = A2 at *
        generalize (t.c a0 : ℤ) * u.c a2 = A3 at *
        generalize (t.c a2 : ℤ) * u.c a0 = A4 at *
        generalize (t.c a0 : ℤ) * u.c a1 = A5 at *
        generalize (t.c a1 : ℤ) * u.c a0 = A6 at *
        omega
    -- the three rows i (p), j (q), l (r)
    have hcovij : (0 < i.c a2 ∨ 0 < j.c a2) → ∀ l, ∃ d : ℕ, 0 < d ∧ d ≤ 2100 ∧ Den (v l) d := by
      intro hc
      have hne : i ≠ j := by
        intro hij
        have hq' : 0 < i.c a1 := by rw [hij]; exact hjq
        have h3 := zero_third hv hs S hmin i him a0 a1 a2 h01 h02 h12 hip hq'
        rcases hc with h | h
        · omega
        · rw [← hij] at h; omega
      have h1 : ∀ l, 0 < i.c l ∨ 0 < j.c l := by
        intro l
        rcases cases3' a0 a1 a2 l h01 h02 h12 with rfl | rfl | rfl
        · exact Or.inl hip
        · exact Or.inr hjq
        · exact hc
      obtain ⟨d, hd0, hd, hden⟩ := lemma12 hv hs hcor S hmin (by omega) i j (pair_le him hjm hne) h1
      exact fin_triden d hd0 (le_trans hd (max_le (le_trans (hDbound i j him hjm hip120 (by omega)) le_rfl) (by norm_num))) hden
    have hcovil : (0 < i.c a1 ∨ 0 < ℓ.c a1) → ∀ l, ∃ d : ℕ, 0 < d ∧ d ≤ 2100 ∧ Den (v l) d := by
      intro hc
      have hne : i ≠ ℓ := by
        intro hij
        have hr' : 0 < i.c a2 := by rw [hij]; exact hℓr
        have h3 := zero_third hv hs S hmin i him a0 a2 a1 h02 h01 h12.symm hip hr'
        rcases hc with h | h
        · omega
        · rw [← hij] at h; omega
      have h1 : ∀ l, 0 < i.c l ∨ 0 < ℓ.c l := by
        intro l
        rcases cases3' a0 a1 a2 l h01 h02 h12 with rfl | rfl | rfl
        · exact Or.inl hip
        · exact hc
        · exact Or.inr hℓr
      obtain ⟨d, hd0, hd, hden⟩ := lemma12 hv hs hcor S hmin (by omega) i ℓ (pair_le him hℓm hne) h1
      exact fin_triden d hd0 (le_trans hd (max_le (le_trans (hDbound i ℓ him hℓm hip120 (by omega)) le_rfl) (by norm_num))) hden
    have hcovjl : (0 < j.c a0 ∨ 0 < ℓ.c a0) → ∀ l, ∃ d : ℕ, 0 < d ∧ d ≤ 2100 ∧ Den (v l) d := by
      intro hc
      have hne : j ≠ ℓ := by
        intro hij
        have hr' : 0 < j.c a2 := by rw [hij]; exact hℓr
        have h3 := zero_third hv hs S hmin j hjm a1 a2 a0 h12 h01.symm h02.symm hjq hr'
        rcases hc with h | h
        · omega
        · rw [← hij] at h; omega
      have h1 : ∀ l, 0 < j.c l ∨ 0 < ℓ.c l := by
        intro l
        rcases cases3' a0 a1 a2 l h01 h02 h12 with rfl | rfl | rfl
        · exact hc
        · exact Or.inl hjq
        · exact Or.inr hℓr
      obtain ⟨d, hd0, hd, hden⟩ := lemma12 hv hs hcor S hmin (by omega) j ℓ (pair_le hjm hℓm hne) h1
      exact fin_triden d hd0 (le_trans hd (max_le (le_trans (hDbound j ℓ hjm hℓm (by omega) (by omega)) le_rfl) (by norm_num))) hden
    by_cases c1 : 0 < i.c a2 ∨ 0 < j.c a2
    · exact hcovij c1
    by_cases c2 : 0 < i.c a1 ∨ 0 < ℓ.c a1
    · exact hcovil c2
    by_cases c3 : 0 < j.c a0 ∨ 0 < ℓ.c a0
    · exact hcovjl c3
    -- pure case
    push Not at c1 c2 c3
    have hi1 : i.c a1 = 0 := by omega
    have hi2 : i.c a2 = 0 := by omega
    have hj0 : j.c a0 = 0 := by omega
    have hj2 : j.c a2 = 0 := by omega
    have hl0 : ℓ.c a0 = 0 := by omega
    have hl1 : ℓ.c a1 = 0 := by omega
    obtain ⟨hieq, -⟩ := S.hrows i him
    obtain ⟨hjeq, -⟩ := S.hrows j hjm
    obtain ⟨hleq, -⟩ := S.hrows ℓ hℓm
    unfold Row.sum at hieq hjeq hleq
    rw [sum3' (fun l => (i.c l : ℝ) * v l) a0 a1 a2 h01 h02 h12, hi1, hi2] at hieq
    rw [sum3' (fun l => (j.c l : ℝ) * v l) a0 a1 a2 h01 h02 h12, hj0, hj2] at hjeq
    rw [sum3' (fun l => (ℓ.c l : ℝ) * v l) a0 a1 a2 h01 h02 h12, hl0, hl1] at hleq
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add] at hieq hjeq hleq
    intro l
    rcases cases3' a0 a1 a2 l h01 h02 h12 with e | e | e <;> rw [e]
    · exact ⟨i.c a0, hip, by omega, i.b, by push_cast; exact hieq⟩
    · exact ⟨j.c a1, hjq, by have := hq12row j hjm; omega, j.b, by push_cast; exact hjeq⟩
    · exact ⟨ℓ.c a2, hℓr, by have := hr5row ℓ hℓm; omega, ℓ.b, by push_cast; exact hleq⟩
  · -- no p_i in (0, 120]
    push Not at hi
    have hQle : (S.rows.map (fun w => w.c a1)).sum ≤ S.N := by omega
    have hRle : (S.rows.map (fun w => w.c a2)).sum ≤ S.N := by omega
    set P1 : Multiset Row := S.rows.filter (fun w => 0 < w.c a0) with hP1
    set P2 : Multiset Row := S.rows.filter (fun w => ¬ 0 < w.c a0) with hP2
    have hcardP1 : 121 * P1.card ≤ (P1.map (fun w => w.c a0)).sum := by
      have := Multiset.card_nsmul_le_sum (s := P1.map (fun w => w.c a0)) (a := 121) (by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hx
        rw [hP1, Multiset.mem_filter] at hw
        have := hi w hw.1 hw.2
        omega)
      simpa [mul_comm] using this
    have hP1sum : (P1.map (fun w => w.c a0)).sum ≤ S.N :=
      le_trans (sum_filter_le S.rows (fun w => 0 < w.c a0) (fun w => w.c a0)) hPle
    have hRsplit : (S.rows.map (fun w => w.c a2)).sum = (P1.map (fun w => w.c a2)).sum + (P2.map (fun w => w.c a2)).sum :=
      sum_split S.rows (fun w => 0 < w.c a0) (fun w => w.c a2)
    have hQsplit : (S.rows.map (fun w => w.c a1)).sum = (P1.map (fun w => w.c a1)).sum + (P2.map (fun w => w.c a1)).sum :=
      sum_split S.rows (fun w => 0 < w.c a0) (fun w => w.c a1)
    have hSrP1 : (P1.map (fun w => w.c a2)).sum ≤ 5 * P1.card := by
      have := Multiset.sum_le_card_nsmul (P1.map (fun w => w.c a2)) 5 (by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hx
        exact hr5row w (Multiset.mem_of_le (Multiset.filter_le _ _) hw))
      simpa [mul_comm] using this
    have hSqP1 : (P1.map (fun w => w.c a1)).sum ≤ 12 * P1.card := by
      have := Multiset.sum_le_card_nsmul (P1.map (fun w => w.c a1)) 12 (by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hx
        exact hq12row w (Multiset.mem_of_le (Multiset.filter_le _ _) hw))
      simpa [mul_comm] using this
    have hP2mem : ∀ w ∈ P2, w ∈ S.rows ∧ w.c a0 = 0 := by
      intro w hw
      rw [hP2, Multiset.mem_filter] at hw
      exact ⟨hw.1, by omega⟩
    have hSrP2 : (P2.map (fun w => w.c a2)).sum ≤ S.N :=
      le_trans (sum_filter_le S.rows (fun w => ¬ 0 < w.c a0) (fun w => w.c a2)) hRle
    have hSqP2 : (P2.map (fun w => w.c a1)).sum ≤ S.N :=
      le_trans (sum_filter_le S.rows (fun w => ¬ 0 < w.c a0) (fun w => w.c a1)) hQle
    by_cases hdet : ∃ t ∈ P2, ∃ u ∈ P2, (t.c a1 : ℤ) * u.c a2 ≠ (t.c a2 : ℤ) * u.c a1
    · obtain ⟨t, ht, u, hu, hne⟩ := hdet
      obtain ⟨htm, ht0⟩ := hP2mem t ht
      obtain ⟨hum, hu0⟩ := hP2mem u hu
      have hDne : D3 t u ≠ 0 := by
        rcases D3_perm t u a0 a1 a2 h01 h02 h12 with h | h <;> rw [h] <;> unfold dexp <;> simp [ht0, hu0] <;> intro hh <;> apply hne <;> linarith
      obtain ⟨ht, -⟩ := S.hrows t htm
      obtain ⟨hu', -⟩ := S.hrows u hum
      have hden := triden_of_det hs t u ht hu' hDne
      have hDb : (D3 t u).natAbs ≤ 60 := by
        have b1 : (t.c a1 : ℤ) * u.c a2 ≤ 60 := by exact_mod_cast (Nat.mul_le_mul (hq12row t htm) (hr5row u hum) : t.c a1 * u.c a2 ≤ 12 * 5)
        have b2 : (t.c a2 : ℤ) * u.c a1 ≤ 60 := by exact_mod_cast (Nat.mul_le_mul (hr5row t htm) (hq12row u hum) : t.c a2 * u.c a1 ≤ 5 * 12)
        have g1 : (0 : ℤ) ≤ (t.c a1 : ℤ) * u.c a2 := by positivity
        have g2 : (0 : ℤ) ≤ (t.c a2 : ℤ) * u.c a1 := by positivity
        rcases D3_perm t u a0 a1 a2 h01 h02 h12 with h | h <;> rw [h] <;> unfold dexp <;> simp [ht0, hu0] <;>
        · generalize (t.c a1 : ℤ) * u.c a2 = A1 at *
          generalize (t.c a2 : ℤ) * u.c a1 = A2 at *
          omega
      exact fin_triden _ (Int.natAbs_pos.2 hDne) (by omega) hden
    · push Not at hdet
      -- ratio 1 is impossible
      have lam1 : ∀ w ∈ P2, w.c a1 ≠ w.c a2 := by
        intro w hw hqr
        obtain ⟨hwm, hw0⟩ := hP2mem w hw
        obtain ⟨hweq, hb⟩ := S.hrows w hwm
        unfold Row.sum at hweq
        rw [sum3' (fun l => (w.c l : ℝ) * v l) a0 a1 a2 h01 h02 h12, hw0, ← hqr] at hweq
        simp only [Nat.cast_zero, zero_mul, zero_add] at hweq
        have hkY : (w.c a1 : ℝ) * (v a1 + v a2) = w.b := by linarith
        have hyz1 : v a1 + v a2 < 1 := by linarith
        have hyz2 : 2 / 3 < v a1 + v a2 := by linarith
        have hb12 : (1 : ℝ) ≤ w.b := by rcases hb with h | h <;> simp [h]
        have hb2 : (w.b : ℝ) ≤ 2 := by rcases hb with h | h <;> simp [h]
        by_cases hk : w.c a1 ≤ 2
        · have hcases : w.c a1 = 0 ∨ w.c a1 = 1 ∨ w.c a1 = 2 := by omega
          rcases hcases with h | h | h <;> rcases hb with hb | hb <;> rw [h, hb] at hkY <;> push_cast at hkY <;> nlinarith
        · push Not at hk
          have : (3 : ℝ) ≤ w.c a1 := by exact_mod_cast hk
          nlinarith
      have hgtcase : (∀ w ∈ P2, w.c a2 < w.c a1) ∨ (∀ w ∈ P2, w.c a1 < w.c a2) ∨ False := by
        by_cases hgt : ∀ w ∈ P2, w.c a2 < w.c a1
        · exact Or.inl hgt
        · by_cases hlt : ∀ w ∈ P2, w.c a1 < w.c a2
          · exact Or.inr (Or.inl hlt)
          · right; right
            push Not at hgt hlt
            obtain ⟨w1, hw1, h1⟩ := hgt
            obtain ⟨w2, hw2, h2⟩ := hlt
            have l1 := lam1 w1 hw1
            have l2 := lam1 w2 hw2
            have e := hdet w1 hw1 w2 hw2
            have hq1 : w1.c a1 < w1.c a2 := by omega
            have hq2 : w2.c a2 < w2.c a1 := by omega
            have hq1' : (w1.c a1 : ℤ) + 1 ≤ w1.c a2 := by exact_mod_cast hq1
            have hq2' : (w2.c a2 : ℤ) + 1 ≤ w2.c a1 := by exact_mod_cast hq2
            have n1 : (0 : ℤ) ≤ w1.c a1 := by positivity
            have n2 : (0 : ℤ) ≤ w2.c a2 := by positivity
            nlinarith
      rcases hgtcase with hgt | hlt | hf
      · exfalso
        have h6 : 6 * (P2.map (fun w => w.c a2)).sum ≤ 5 * (P2.map (fun w => w.c a1)).sum := by
          rw [← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_left]
          refine Multiset.sum_map_le_sum_map _ _ (fun w hw => ?_)
          obtain ⟨hwm, -⟩ := hP2mem w hw
          have := hr5row w hwm
          have := hgt w hw
          omega
        omega
      · exfalso
        have h6 : 5 * (P2.map (fun w => w.c a1)).sum ≤ 4 * (P2.map (fun w => w.c a2)).sum := by
          rw [← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_left]
          refine Multiset.sum_map_le_sum_map _ _ (fun w hw => ?_)
          obtain ⟨hwm, -⟩ := hP2mem w hw
          have := hr5row w hwm
          have := hlt w hw
          omega
        omega
      · exact absurd hf (by simp)

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.lemma13_b
