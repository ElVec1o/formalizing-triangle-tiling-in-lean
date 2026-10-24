-- Draft/LaczFormal4l.lean -- Laczkovich, DCG 19 (1998), LEMMA 12, case B (a coordinate used by both rows), D = 0, failing pair (a0,a1)  [printed "Case I: p_k = q_k for every k != i, j"], formal:
--   rows t = (p,0,r_i), u = (0,p,r_j) with p = r_i + r_j (Lemma 11), minimal system, N > 8n+16, every other row and corner has c_{a0} = c_{a1}  ==>  x,y,z rational with denominator <= 50.
--   (printed: z <= 1/3 gives x or y >= 1/3, p_k <= 6, x+y = b_k/p_k, denominators <= 36; z > 1/3 gives r_k <= 5, z = b_k/r_k, denominators <= 5 p_i <= 50.)
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Lemma 12), Beeson, Beeson-Zhang.
import Erdos634.Draft.LaczFormal4k

open scoped BigOperators Classical

namespace Erdos634.Draft.LaczFormal4

set_option maxHeartbeats 3200000

theorem coord_lt_corner {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ} (hv : ∀ l, 0 < v l) (hcor : ∀ i, a i < 2)
    (S : MSys n a v) (l : Fin 3) (m : ℕ) (hm : 0 < m) (hl : 1 / (m : ℝ) < v l) (i : Fin n) : S.cc i l < 2 * m := by
  by_contra hcon
  push Not at hcon
  have hnn : ∀ k : Fin 3, 0 ≤ (S.cc i k : ℝ) * v k := fun k => mul_nonneg (Nat.cast_nonneg _) (hv k).le
  have hle : (S.cc i l : ℝ) * v l ≤ 2 := by
    have hsum : ∑ k, (S.cc i k : ℝ) * v k ≤ 2 := by
      rcases S.hc i with h | h <;> linarith [hcor i]
    have := Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ l)
    linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : (2 * m : ℝ) ≤ S.cc i l := by exact_mod_cast hcon
  have hpos : (0 : ℝ) < S.cc i l := by linarith
  have : (S.cc i l : ℝ) * (1 / m) < S.cc i l * v l := mul_lt_mul_of_pos_left hl hpos
  have h2 : (S.cc i l : ℝ) * (1 / m) ≥ 2 := by
    rw [mul_one_div, ge_iff_le, le_div_iff₀ hmr]; linarith
  linarith

theorem coord_lt_row {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ} (hv : ∀ l, 0 < v l)
    (S : MSys n a v) (l : Fin 3) (m : ℕ) (hm : 0 < m) (hl : 1 / (m : ℝ) < v l) (w : Row) (hw : w ∈ S.rows) : w.c l < 2 * m := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hweq, hb⟩ := S.hrows w hw
  have hnn : ∀ k : Fin 3, 0 ≤ (w.c k : ℝ) * v k := fun k => mul_nonneg (Nat.cast_nonneg _) (hv k).le
  have hb2 : (w.b : ℝ) ≤ 2 := by rcases hb with h | h <;> simp [h]
  have hle : (w.c l : ℝ) * v l ≤ 2 := by
    have := Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ l)
    unfold Row.sum at hweq
    linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : (2 * m : ℝ) ≤ w.c l := by exact_mod_cast hcon
  have hpos : (0 : ℝ) < w.c l := by linarith
  have : (w.c l : ℝ) * (1 / m) < w.c l * v l := mul_lt_mul_of_pos_left hl hpos
  have h2 : (w.c l : ℝ) * (1 / m) ≥ 2 := by
    rw [mul_one_div, ge_iff_le, le_div_iff₀ hmr]; linarith
  linarith

/-- A row positive at two coordinates is zero at the third (minimality). -/
theorem zero_third {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ} (hv : ∀ l, 0 < v l) (hs : v 0 + v 1 + v 2 = 1)
    (S : MSys n a v) (hmin : S.IsMin) (w : Row) (hw : w ∈ S.rows) (b0 b1 b2 : Fin 3) (d01 : b0 ≠ b1) (d02 : b0 ≠ b2) (d12 : b1 ≠ b2)
    (p0 : 0 < w.c b0) (p1 : 0 < w.c b1) : w.c b2 = 0 := by
  rcases min_zero hv hs S hmin w hw with h | h | h
  · rcases cases3' b0 b1 b2 0 d01 d02 d12 with e | e | e <;> subst e <;> omega
  · rcases cases3' b0 b1 b2 1 d01 d02 d12 with e | e | e <;> subst e <;> omega
  · rcases cases3' b0 b1 b2 2 d01 d02 d12 with e | e | e <;> subst e <;> omega

/-- A row with `c b0 = c b1` and positive at `b2` vanishes at `b0` and `b1`. -/
theorem zero_pair {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ} (hv : ∀ l, 0 < v l) (hs : v 0 + v 1 + v 2 = 1)
    (S : MSys n a v) (hmin : S.IsMin) (w : Row) (hw : w ∈ S.rows) (b0 b1 b2 : Fin 3) (d01 : b0 ≠ b1) (d02 : b0 ≠ b2) (d12 : b1 ≠ b2)
    (p2 : 0 < w.c b2) (heq : w.c b0 = w.c b1) : w.c b0 = 0 := by
  rcases min_zero hv hs S hmin w hw with h | h | h
  · rcases cases3' b0 b1 b2 0 d01 d02 d12 with e | e | e <;> subst e <;> omega
  · rcases cases3' b0 b1 b2 1 d01 d02 d12 with e | e | e <;> subst e <;> omega
  · rcases cases3' b0 b1 b2 2 d01 d02 d12 with e | e | e <;> subst e <;> omega

/-- The two equations of the frame `t = (p,0,r_i)`, `u = (0,p,r_j)`. -/
theorem frameB_eqs {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ} (S : MSys n a v) (a0 a1 a2 : Fin 3) (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2)
    (t u : Row) (htu : ({t, u} : Multiset Row) ≤ S.rows) (ht1 : t.c a1 = 0) (hu0 : u.c a0 = 0) (hpq : t.c a0 = u.c a1) :
    ((t.c a0 : ℝ) * v a0 + (t.c a2 : ℝ) * v a2 = t.b) ∧ ((t.c a0 : ℝ) * v a1 + (u.c a2 : ℝ) * v a2 = u.b) := by
  have htm : t ∈ S.rows := Multiset.mem_of_le htu (by simp)
  have hum : u ∈ S.rows := Multiset.mem_of_le htu (by simp)
  obtain ⟨hteq, -⟩ := S.hrows t htm
  obtain ⟨hueq, -⟩ := S.hrows u hum
  unfold Row.sum at hteq hueq
  rw [sum3' (fun l => (t.c l : ℝ) * v l) a0 a1 a2 h01 h02 h12, ht1] at hteq
  rw [sum3' (fun l => (u.c l : ℝ) * v l) a0 a1 a2 h01 h02 h12, hu0, ← hpq] at hueq
  simp only [Nat.cast_zero, zero_mul, add_zero, zero_add] at hteq hueq
  exact ⟨by linarith, by linarith⟩

/-- **Lemma 12, case B, failing pair (a0, a1).** -/
theorem lemma12_B_I {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ} (hv : ∀ l, 0 < v l) (hs : v 0 + v 1 + v 2 = 1) (hcor : ∀ i, a i < 2)
    (S : MSys n a v) (hmin : S.IsMin) (hN : 8 * n + 16 < S.N) (a0 a1 a2 : Fin 3) (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2)
    (t u : Row) (htu : ({t, u} : Multiset Row) ≤ S.rows)
    (ht1 : t.c a1 = 0) (hu0 : u.c a0 = 0) (htp : 0 < t.c a0) (htr : 0 < t.c a2) (huq : 0 < u.c a1) (hur : 0 < u.c a2)
    (hpq : t.c a0 = u.c a1) (hsum : t.c a0 = t.c a2 + u.c a2)
    (hfc : ∀ i, S.cc i a0 = S.cc i a1) (hfr : ∀ w ∈ S.rows - ({t, u} : Multiset Row), w.c a0 = w.c a1) :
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
  by_cases hZle : v a2 ≤ 1 / 3
  · -- z <= 1/3: x >= 1/3 or y >= 1/3
    obtain ⟨l, hl01, hl3, hp6⟩ : ∃ l, (l = a0 ∨ l = a1) ∧ 1 / (3 : ℝ) ≤ v l ∧ t.c a0 ≤ 6 := by
      by_cases hx : 1 / (3 : ℝ) ≤ v a0
      · refine ⟨a0, Or.inl rfl, hx, ?_⟩
        have : (t.c a0 : ℝ) * v a0 ≤ 2 := by nlinarith
        have h6 : (t.c a0 : ℝ) ≤ 6 := by nlinarith [(Nat.cast_nonneg (t.c a0) : (0 : ℝ) ≤ t.c a0)]
        exact_mod_cast h6
      · have hy : 1 / (3 : ℝ) ≤ v a1 := by linarith
        refine ⟨a1, Or.inr rfl, hy, ?_⟩
        have : (t.c a0 : ℝ) * v a1 ≤ 2 := by nlinarith
        have h6 : (t.c a0 : ℝ) ≤ 6 := by nlinarith [(Nat.cast_nonneg (t.c a0) : (0 : ℝ) ≤ t.c a0)]
        exact_mod_cast h6
    have hBc : ∀ i, S.cc i l ≤ 6 := fun i => by
      have := coord_le_corner hv hcor S l 3 (by norm_num) (by simpa using hl3) i
      omega
    have hcontr : t.c l + u.c l = t.c a0 := by
      rcases hl01 with rfl | rfl
      · omega
      · omega
    obtain ⟨w, hw, hwpos⟩ := S.exists_row_pos l 6 hBc {t, u} htu (by rw [pair_sum, hcontr]; omega)
    have hwm : w ∈ S.rows := Multiset.mem_of_le (tsub_le_self) hw
    have hw01 := hfr w hw
    have hwpos0 : 0 < w.c a0 := by
      rcases hl01 with rfl | rfl
      · exact hwpos
      · rw [hw01]; exact hwpos
    have hwpos1 : 0 < w.c a1 := by rw [← hw01]; exact hwpos0
    have hwb : w.c a0 ≤ 6 := by
      have := coord_le_row hv S l 3 (by norm_num) (by simpa using hl3) w hwm
      rcases hl01 with rfl | rfl
      · omega
      · omega
    have hwz : w.c a2 = 0 := zero_third hv hs S hmin w hwm a0 a1 a2 h01 h02 h12 hwpos0 hwpos1
    obtain ⟨hweq, -⟩ := S.hrows w hwm
    unfold Row.sum at hweq
    rw [sum3' (fun l => (w.c l : ℝ) * v l) a0 a1 a2 h01 h02 h12, hwz, ← hw01] at hweq
    simp only [Nat.cast_zero, zero_mul, add_zero] at hweq
    have hwXY : (w.c a0 : ℝ) * (v a0 + v a1) = w.b := by linarith
    have dXY : Den (v a0 + v a1) (w.c a0) := ⟨w.b, by push_cast; exact hwXY⟩
    have dZ : Den (v a2) (w.c a0) := by
      have h1 : Den ((1 : ℤ) : ℝ) (w.c a0) := Den.int 1 _
      have := h1.sub dXY
      have e : v a2 = ((1 : ℤ) : ℝ) - (v a0 + v a1) := by push_cast; linarith
      rw [e]; exact this
    have dX : Den (v a0) (w.c a0 * t.c a0) :=
      Den.of_lin (t.c a0) htp (t.c a2) t.b dZ (by push_cast; exact hteq)
    have dY : Den (v a1) (w.c a0 * t.c a0) :=
      Den.of_lin (t.c a0) htp (u.c a2) u.b dZ (by push_cast; exact hueq)
    have dZ' : Den (v a2) (w.c a0 * t.c a0) := dZ.dvd (Dvd.intro _ rfl)
    refine ⟨w.c a0 * t.c a0, by positivity, ?_, triden_of_abc a0 a1 a2 h01 h02 h12 dX dY dZ'⟩
    calc w.c a0 * t.c a0 ≤ 6 * 6 := Nat.mul_le_mul hwb hp6
      _ ≤ 50 := by norm_num
  · -- z > 1/3: r_k <= 5
    push Not at hZle
    have hBc : ∀ i, S.cc i a2 ≤ 5 := fun i => by
      have := coord_lt_corner hv hcor S a2 3 (by norm_num) (by simpa using hZle) i
      omega
    have hri5 : t.c a2 ≤ 5 := by
      have := coord_lt_row hv S a2 3 (by norm_num) (by simpa using hZle) t htm
      omega
    have hrj5 : u.c a2 ≤ 5 := by
      have := coord_lt_row hv S a2 3 (by norm_num) (by simpa using hZle) u hum
      omega
    obtain ⟨w, hw, hwpos⟩ := S.exists_row_pos a2 5 hBc {t, u} htu (by rw [pair_sum]; omega)
    have hwm : w ∈ S.rows := Multiset.mem_of_le (tsub_le_self) hw
    have hw01 := hfr w hw
    have hw0 : w.c a0 = 0 := zero_pair hv hs S hmin w hwm a0 a1 a2 h01 h02 h12 hwpos hw01
    have hw1 : w.c a1 = 0 := by rw [← hw01]; exact hw0
    have hwr5 : w.c a2 ≤ 5 := by
      have := coord_lt_row hv S a2 3 (by norm_num) (by simpa using hZle) w hwm
      omega
    obtain ⟨hweq, -⟩ := S.hrows w hwm
    unfold Row.sum at hweq
    rw [sum3' (fun l => (w.c l : ℝ) * v l) a0 a1 a2 h01 h02 h12, hw0, hw1] at hweq
    simp only [Nat.cast_zero, zero_mul, zero_add] at hweq
    have dZ : Den (v a2) (w.c a2) := ⟨w.b, by push_cast; exact hweq⟩
    have dX : Den (v a0) (w.c a2 * t.c a0) :=
      Den.of_lin (t.c a0) htp (t.c a2) t.b dZ (by push_cast; exact hteq)
    have dY : Den (v a1) (w.c a2 * t.c a0) :=
      Den.of_lin (t.c a0) htp (u.c a2) u.b dZ (by push_cast; exact hueq)
    have dZ' : Den (v a2) (w.c a2 * t.c a0) := dZ.dvd (Dvd.intro _ rfl)
    refine ⟨w.c a2 * t.c a0, by positivity, ?_, triden_of_abc a0 a1 a2 h01 h02 h12 dX dY dZ'⟩
    calc w.c a2 * t.c a0 ≤ 5 * 10 := Nat.mul_le_mul hwr5 (by omega)
      _ ≤ 50 := by norm_num

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.lemma12_B_I
