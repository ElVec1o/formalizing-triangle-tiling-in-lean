-- Draft/LaczFormal4m.lean -- Laczkovich, DCG 19 (1998), LEMMA 12, case B (a coordinate used by both rows), D = 0: failing pair (a0,a2) [printed "Case II: p_k = r_k"], and the dispatch
-- over the three possible failing pairs (the pair (a1,a2) [printed "Case III"] is Case II in the frame with the two rows and a0, a1 exchanged).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Lemma 12), Beeson, Beeson-Zhang.
import Erdos634.Draft.LaczFormal4l

open scoped BigOperators Classical

namespace Erdos634.Draft.LaczFormal4

set_option maxHeartbeats 3200000

theorem lemma12_B_II {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ} (hv : ∀ l, 0 < v l) (hs : v 0 + v 1 + v 2 = 1) (hcor : ∀ i, a i < 2)
    (S : MSys n a v) (hmin : S.IsMin) (hN : 8 * n + 16 < S.N) (a0 a1 a2 : Fin 3) (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2)
    (t u : Row) (htu : ({t, u} : Multiset Row) ≤ S.rows)
    (ht1 : t.c a1 = 0) (hu0 : u.c a0 = 0) (htp : 0 < t.c a0) (htr : 0 < t.c a2) (huq : 0 < u.c a1) (hur : 0 < u.c a2)
    (hpq : t.c a0 = u.c a1) (hsum : t.c a0 = t.c a2 + u.c a2)
    (hfr : ∀ w ∈ S.rows - ({t, u} : Multiset Row), w.c a0 = w.c a2) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 50 ∧ TriDen v d := by
  have htm : t ∈ S.rows := Multiset.mem_of_le htu (by simp)
  have hum : u ∈ S.rows := Multiset.mem_of_le htu (by simp)
  obtain ⟨hbt1, hbt⟩ := S.hrows t htm
  obtain ⟨hbu1, hbu⟩ := S.hrows u hum
  obtain ⟨hteq, hueq⟩ := frameB_eqs S a0 a1 a2 h01 h02 h12 t u htu ht1 hu0 hpq
  have hs' : v a0 + v a1 + v a2 = 1 := by rw [← sum3' v a0 a1 a2 h01 h02 h12, Fin.sum_univ_three]; exact hs
  have hX := hv a0
  have hY := hv a1
  have hZ := hv a2
  have hb2t : (t.b : ℝ) ≤ 2 := by rcases hbt with h | h <;> simp [h]
  have hb2u : (u.b : ℝ) ≤ 2 := by rcases hbu with h | h <;> simp [h]
  have pnn : (0 : ℝ) ≤ (t.c a2 : ℝ) * v a2 := by positivity
  have pnn' : (0 : ℝ) ≤ (u.c a2 : ℝ) * v a2 := by positivity
  have pnn2 : (0 : ℝ) ≤ (t.c a0 : ℝ) * v a0 := by positivity
  have pnn3 : (0 : ℝ) ≤ (t.c a0 : ℝ) * v a1 := by positivity
  -- tail for a row positive at a0 and a2 with equal coefficients
  have tailA : ∀ w ∈ S.rows - ({t, u} : Multiset Row), 0 < w.c a0 → w.c a0 ≤ 6 → u.c a2 ≤ 6 →
      ∃ d : ℕ, 0 < d ∧ d ≤ 50 ∧ TriDen v d := by
    intro w hw hp hb6 hr6
    have hwm : w ∈ S.rows := Multiset.mem_of_le (tsub_le_self) hw
    have hw02 := hfr w hw
    have hwp2 : 0 < w.c a2 := by rw [← hw02]; exact hp
    have hwz : w.c a1 = 0 := zero_third hv hs S hmin w hwm a0 a2 a1 h02 h01 h12.symm hp hwp2
    obtain ⟨hweq, -⟩ := S.hrows w hwm
    unfold Row.sum at hweq
    rw [sum3' (fun l => (w.c l : ℝ) * v l) a0 a1 a2 h01 h02 h12, hwz, ← hw02] at hweq
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add] at hweq
    have hwXZ : (w.c a0 : ℝ) * (v a0 + v a2) = w.b := by linarith
    have dXZ : Den (v a0 + v a2) (w.c a0) := ⟨w.b, by push_cast; exact hwXZ⟩
    have dY : Den (v a1) (w.c a0) := by
      have h1 : Den ((1 : ℤ) : ℝ) (w.c a0) := Den.int 1 _
      have := h1.sub dXZ
      have e : v a1 = ((1 : ℤ) : ℝ) - (v a0 + v a2) := by push_cast; linarith
      rw [e]; exact this
    have dZ : Den (v a2) (w.c a0 * u.c a2) :=
      Den.of_lin (u.c a2) hur (t.c a0) u.b dY (by push_cast; linarith)
    have dY' : Den (v a1) (w.c a0 * u.c a2) := dY.dvd (Dvd.intro _ rfl)
    have dX : Den (v a0) (w.c a0 * u.c a2) := by
      have h1 : Den ((1 : ℤ) : ℝ) (w.c a0 * u.c a2) := Den.int 1 _
      have := (h1.sub dY').sub dZ
      have e : v a0 = ((1 : ℤ) : ℝ) - v a1 - v a2 := by push_cast; linarith
      rw [e]; exact this
    refine ⟨w.c a0 * u.c a2, by positivity, ?_, triden_of_abc a0 a1 a2 h01 h02 h12 dX dY' dZ⟩
    calc w.c a0 * u.c a2 ≤ 6 * 6 := Nat.mul_le_mul hb6 hr6
      _ ≤ 50 := by norm_num
  by_cases hx : 1 / (3 : ℝ) ≤ v a0
  · -- x >= 1/3
    have hp6 : t.c a0 ≤ 6 := by
      have : (t.c a0 : ℝ) * v a0 ≤ 2 := by nlinarith
      have h6 : (t.c a0 : ℝ) ≤ 6 := by nlinarith [(Nat.cast_nonneg (t.c a0) : (0 : ℝ) ≤ t.c a0)]
      exact_mod_cast h6
    have hBc : ∀ i, S.cc i a0 ≤ 6 := fun i => by
      have := coord_le_corner hv hcor S a0 3 (by norm_num) (by simpa using hx) i
      omega
    obtain ⟨w, hw, hwpos⟩ := S.exists_row_pos a0 6 hBc {t, u} htu (by rw [pair_sum, hu0]; omega)
    have hwm : w ∈ S.rows := Multiset.mem_of_le (tsub_le_self) hw
    have hwb : w.c a0 ≤ 6 := by
      have := coord_le_row hv S a0 3 (by norm_num) (by simpa using hx) w hwm
      omega
    exact tailA w hw hwpos hwb (by omega)
  · push Not at hx
    by_cases hz : 1 / (3 : ℝ) ≤ v a2
    · -- z >= 1/3
      have hri6 : t.c a2 ≤ 6 := by
        have := coord_le_row hv S a2 3 (by norm_num) (by simpa using hz) t htm
        omega
      have hrj6 : u.c a2 ≤ 6 := by
        have := coord_le_row hv S a2 3 (by norm_num) (by simpa using hz) u hum
        omega
      have hBc : ∀ i, S.cc i a2 ≤ 6 := fun i => by
        have := coord_le_corner hv hcor S a2 3 (by norm_num) (by simpa using hz) i
        omega
      obtain ⟨w, hw, hwpos⟩ := S.exists_row_pos a2 6 hBc {t, u} htu (by rw [pair_sum]; omega)
      have hwm : w ∈ S.rows := Multiset.mem_of_le (tsub_le_self) hw
      have hw02 := hfr w hw
      have hwb : w.c a0 ≤ 6 := by
        have := coord_le_row hv S a2 3 (by norm_num) (by simpa using hz) w hwm
        omega
      exact tailA w hw (by rw [hw02]; exact hwpos) hwb hrj6
    · push Not at hz
      -- y >= 1/3
      have hy : 1 / (3 : ℝ) ≤ v a1 := by linarith
      have hp6 : t.c a0 ≤ 6 := by
        have : (t.c a0 : ℝ) * v a1 ≤ 2 := by nlinarith
        have h6 : (t.c a0 : ℝ) ≤ 6 := by nlinarith [(Nat.cast_nonneg (t.c a0) : (0 : ℝ) ≤ t.c a0)]
        exact_mod_cast h6
      have hBc : ∀ i, S.cc i a1 ≤ 6 := fun i => by
        have := coord_le_corner hv hcor S a1 3 (by norm_num) (by simpa using hy) i
        omega
      obtain ⟨w, hw, hwpos⟩ := S.exists_row_pos a1 6 hBc {t, u} htu (by rw [pair_sum, ht1]; omega)
      have hwm : w ∈ S.rows := Multiset.mem_of_le (tsub_le_self) hw
      have hw02 := hfr w hw
      have hw0 : w.c a0 = 0 := zero_pair hv hs S hmin w hwm a0 a2 a1 h02 h01 h12.symm hwpos hw02
      have hw2 : w.c a2 = 0 := by rw [← hw02]; exact hw0
      have hwb : w.c a1 ≤ 6 := by
        have := coord_le_row hv S a1 3 (by norm_num) (by simpa using hy) w hwm
        omega
      obtain ⟨hweq, -⟩ := S.hrows w hwm
      unfold Row.sum at hweq
      rw [sum3' (fun l => (w.c l : ℝ) * v l) a0 a1 a2 h01 h02 h12, hw0, hw2] at hweq
      simp only [Nat.cast_zero, zero_mul, zero_add, add_zero] at hweq
      have dY : Den (v a1) (w.c a1) := ⟨w.b, by push_cast; exact hweq⟩
      have dZ : Den (v a2) (w.c a1 * u.c a2) :=
        Den.of_lin (u.c a2) hur (t.c a0) u.b dY (by push_cast; linarith)
      have dY' : Den (v a1) (w.c a1 * u.c a2) := dY.dvd (Dvd.intro _ rfl)
      have dX : Den (v a0) (w.c a1 * u.c a2) := by
        have h1 : Den ((1 : ℤ) : ℝ) (w.c a1 * u.c a2) := Den.int 1 _
        have := (h1.sub dY').sub dZ
        have e : v a0 = ((1 : ℤ) : ℝ) - v a1 - v a2 := by push_cast; linarith
        rw [e]; exact this
      refine ⟨w.c a1 * u.c a2, by positivity, ?_, triden_of_abc a0 a1 a2 h01 h02 h12 dX dY' dZ⟩
      calc w.c a1 * u.c a2 ≤ 6 * 6 := Nat.mul_le_mul hwb (by omega)
        _ ≤ 50 := by norm_num

/-- **Lemma 12, case B (D = 0, common coordinate)**: after Lemma 11 (`p = q = r_i + r_j`). -/
theorem lemma12_B {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ} (hv : ∀ l, 0 < v l) (hs : v 0 + v 1 + v 2 = 1) (hcor : ∀ i, a i < 2)
    (S : MSys n a v) (hmin : S.IsMin) (hN : 8 * n + 16 < S.N) (a0 a1 a2 : Fin 3) (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2)
    (t u : Row) (htu : ({t, u} : Multiset Row) ≤ S.rows)
    (ht1 : t.c a1 = 0) (hu0 : u.c a0 = 0) (htp : 0 < t.c a0) (htr : 0 < t.c a2) (huq : 0 < u.c a1) (hur : 0 < u.c a2)
    (hpq : t.c a0 = u.c a1) (hsum : t.c a0 = t.c a2 + u.c a2) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 50 ∧ TriDen v d := by
  have hdl : ∀ l, (({t, u} : Multiset Row).map (fun w => w.c l)).sum = t.c a0 := by
    intro l
    rw [pair_sum]
    rcases cases3' a0 a1 a2 l h01 h02 h12 with rfl | rfl | rfl <;> omega
  obtain ⟨l, l', hll, hc, hr⟩ := S.delete_fail hmin {t, u} htu (t.c a0) htp hdl
  have hcomm : ({u, t} : Multiset Row) = {t, u} := Multiset.pair_comm u t
  have II_swap : (∀ i, S.cc i a1 = S.cc i a2) → (∀ w ∈ S.rows - ({t, u} : Multiset Row), w.c a1 = w.c a2) →
      ∃ d : ℕ, 0 < d ∧ d ≤ 50 ∧ TriDen v d := by
    intro _ hfr
    refine lemma12_B_II hv hs hcor S hmin hN a1 a0 a2 h01.symm h12 h02 u t (by rw [hcomm]; exact htu)
      hu0 ht1 huq hur htp htr hpq.symm (by omega) ?_
    intro w hw
    rw [hcomm] at hw
    exact hfr w hw
  rcases cases3' a0 a1 a2 l h01 h02 h12 with e | e | e <;> rcases cases3' a0 a1 a2 l' h01 h02 h12 with e' | e' | e' <;>
    rw [e, e'] at hll hc hr
  · exact absurd rfl hll
  · exact lemma12_B_I hv hs hcor S hmin hN a0 a1 a2 h01 h02 h12 t u htu ht1 hu0 htp htr huq hur hpq hsum hc hr
  · exact lemma12_B_II hv hs hcor S hmin hN a0 a1 a2 h01 h02 h12 t u htu ht1 hu0 htp htr huq hur hpq hsum hr
  · exact lemma12_B_I hv hs hcor S hmin hN a0 a1 a2 h01 h02 h12 t u htu ht1 hu0 htp htr huq hur hpq hsum
      (fun i => (hc i).symm) (fun w hw => (hr w hw).symm)
  · exact absurd rfl hll
  · exact II_swap hc hr
  · exact lemma12_B_II hv hs hcor S hmin hN a0 a1 a2 h01 h02 h12 t u htu ht1 hu0 htp htr huq hur hpq hsum
      (fun w hw => (hr w hw).symm)
  · exact II_swap (fun i => (hc i).symm) (fun w hw => (hr w hw).symm)
  · exact absurd rfl hll

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.lemma12_B
