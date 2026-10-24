-- Draft/LaczFormal4j.lean -- Laczkovich, DCG 19 (1998), LEMMA 12, case "max(min(p_i,p_j), min(q_i,q_j), min(r_i,r_j)) = 0" (disjoint supports of the two rows), formal:
--   rows t = (p,0,0), u = (0,q,r) in the coordinates (a0,a1,a2), D = 0 (i.e. q = r), minimal system, N > 8n+16  ==>  x, y, z rational with a common denominator <= 32.
--   (Printed: p_i = q_j gives p_i = b_i + b_j <= 4 and x >= 1/4, delete both rows, (iv) must fail, so p_k = q_k for all k != i, j (or p_k = r_k); p_i != q_j leaves four pairs of equations each replaceable by ONE equation:
--    here this is a contradiction with minimality (the replacement keeps (iv)), `arith_lt2` + `MSys.not_replace_of_min`.)
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Lemma 12), Beeson, Beeson-Zhang.
import Erdos634.Draft.LaczFormal4i

open scoped BigOperators Classical

namespace Erdos634.Draft.LaczFormal4

set_option maxHeartbeats 3200000

theorem mem_sub_pair {rows : Multiset Row} {t u w : Row} (hw : w ∈ rows) (h1 : w ≠ t) (h2 : w ≠ u) :
    w ∈ rows - ({t, u} : Multiset Row) := by
  rw [← Multiset.count_pos, Multiset.count_sub]
  have h0 : Multiset.count w ({t, u} : Multiset Row) = 0 := by
    rw [Multiset.count_eq_zero]
    simp [h1, h2]
  have := Multiset.count_pos.2 hw
  omega

theorem pair_sum {t u : Row} (l : Fin 3) : (({t, u} : Multiset Row).map (fun w => w.c l)).sum = t.c l + u.c l := by
  simp

theorem arith_lt2 (pi qj bi bj : ℕ) (hpi : 0 < pi) (hqj : 0 < qj) (hbi : bi = 1 ∨ bi = 2) (hbj : bj = 1 ∨ bj = 2)
    (hlt : pi < qj) (E2 : pi * qj = bi * qj + bj * pi) :
    (pi = 2 ∧ bi = 1 ∧ qj = 4 ∧ bj = 2) ∨ (pi = 3 ∧ bi = 2 ∧ qj = 6 ∧ bj = 2) := by
  rcases hbi with rfl | rfl <;> rcases hbj with rfl | rfl <;>
  · have hp3 : pi ≤ 3 := by nlinarith
    interval_cases pi <;>
    · have hq6 : qj ≤ 6 := by omega
      interval_cases qj <;> omega

/-- Case A with the failing pair `(a0, a1)` (every remaining row and corner has equal `a0`- and `a1`-coefficient). -/
theorem lemma12_A_core {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ} (hv : ∀ l, 0 < v l) (hs : v 0 + v 1 + v 2 = 1) (hcor : ∀ i, a i < 2)
    (S : MSys n a v) (hmin : S.IsMin) (hN : 8 * n + 16 < S.N) (a0 a1 a2 : Fin 3) (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2)
    (t u : Row) (htu : ({t, u} : Multiset Row) ≤ S.rows)
    (ht1 : t.c a1 = 0) (ht2 : t.c a2 = 0) (htp : 0 < t.c a0) (hu0 : u.c a0 = 0) (huq : 0 < u.c a1) (hur : 0 < u.c a2)
    (hqr : u.c a1 = u.c a2) (hpq : t.c a0 = u.c a1)
    (hfc : ∀ i, S.cc i a0 = S.cc i a1) (hfr : ∀ w ∈ S.rows - ({t, u} : Multiset Row), w.c a0 = w.c a1) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 50 ∧ TriDen v d := by
  have htm : t ∈ S.rows := Multiset.mem_of_le htu (by simp)
  have hum : u ∈ S.rows := Multiset.mem_of_le htu (by simp)
  obtain ⟨hteq, hbt⟩ := S.hrows t htm
  obtain ⟨hueq, hbu⟩ := S.hrows u hum
  unfold Row.sum at hteq hueq
  rw [sum3' (fun l => (t.c l : ℝ) * v l) a0 a1 a2 h01 h02 h12, ht1, ht2] at hteq
  rw [sum3' (fun l => (u.c l : ℝ) * v l) a0 a1 a2 h01 h02 h12, hu0, ← hqr] at hueq
  simp only [Nat.cast_zero, zero_mul, add_zero, zero_add] at hteq hueq
  have hs' : v a0 + v a1 + v a2 = 1 := by rw [← sum3' v a0 a1 a2 h01 h02 h12, Fin.sum_univ_three]; exact hs
  -- p_i = b_i + b_j <= 4
  have hpi : (t.c a0 : ℝ) = t.b + u.b := by
    have h1 : (t.c a0 : ℝ) * (v a0 + v a1 + v a2) = t.c a0 := by rw [hs']; ring
    have h2 : (t.c a0 : ℝ) = (u.c a1 : ℝ) := by exact_mod_cast hpq
    have : (t.c a0 : ℝ) * (v a0 + v a1 + v a2) = (t.c a0 : ℝ) * v a0 + (u.c a1 : ℝ) * v a1 + (u.c a1 : ℝ) * v a2 := by rw [h2]; ring
    linarith
  have hpiN : t.c a0 = t.b + u.b := by exact_mod_cast hpi
  have hbt1 : 1 ≤ t.b := by rcases hbt with h | h <;> omega
  have hbu1 : 1 ≤ u.b := by rcases hbu with h | h <;> omega
  have hpi4 : t.c a0 ≤ 4 := by rcases hbt with h | h <;> rcases hbu with h' | h' <;> omega
  have hX4 : 1 / (4 : ℝ) ≤ v a0 := by
    have hb : (1 : ℝ) ≤ t.b := by exact_mod_cast hbt1
    have hp4 : (t.c a0 : ℝ) ≤ 4 := by exact_mod_cast hpi4
    have : (t.c a0 : ℝ) * v a0 = t.b := hteq
    have hx := (hv a0)
    nlinarith
  -- delete both rows: some row must be positive at a0 outside {t,u}
  have hBc : ∀ i, S.cc i a0 ≤ 8 := fun i => by
    have := coord_le_corner hv hcor S a0 4 (by norm_num) (by simpa using hX4) i
    omega
  have hex := S.exists_row_pos a0 8 hBc {t, u} htu (by rw [pair_sum, hu0]; omega)
  obtain ⟨w, hw, hwpos⟩ := hex
  have hwm : w ∈ S.rows := Multiset.mem_of_le (tsub_le_self) hw
  have hwb : w.c a0 ≤ 8 := by
    have := coord_le_row hv S a0 4 (by norm_num) (by simpa using hX4) w hwm
    omega
  have hw01 := hfr w hw
  obtain ⟨hweq, hbw⟩ := S.hrows w hwm
  have hwz : w.c a2 = 0 := by
    rcases min_zero hv hs S hmin w hwm with h | h | h
    · rcases cases3' a0 a1 a2 0 h01 h02 h12 with e | e | e <;> subst e <;> omega
    · rcases cases3' a0 a1 a2 1 h01 h02 h12 with e | e | e <;> subst e <;> omega
    · rcases cases3' a0 a1 a2 2 h01 h02 h12 with e | e | e <;> subst e <;> omega
  unfold Row.sum at hweq
  rw [sum3' (fun l => (w.c l : ℝ) * v l) a0 a1 a2 h01 h02 h12, hwz, ← hw01] at hweq
  simp only [Nat.cast_zero, zero_mul, add_zero] at hweq
  have hwXY : (w.c a0 : ℝ) * (v a0 + v a1) = w.b := by linarith
  have hbw0 : 0 < w.c a0 := hwpos
  -- denominators
  have dX : Den (v a0) (t.c a0) := ⟨t.b, by push_cast; exact hteq⟩
  have dXY : Den (v a0 + v a1) (w.c a0) := ⟨w.b, by push_cast; exact hwXY⟩
  have hd : t.c a0 * w.c a0 ≠ 0 := by positivity
  have dX' : Den (v a0) (t.c a0 * w.c a0) := dX.dvd (Dvd.intro _ rfl)
  have dXY' : Den (v a0 + v a1) (t.c a0 * w.c a0) := dXY.dvd (Dvd.intro_left _ rfl)
  have dY' : Den (v a1) (t.c a0 * w.c a0) := by
    have := dXY'.sub dX'
    simpa using this
  have dZ' : Den (v a2) (t.c a0 * w.c a0) := by
    have h1 : Den ((1 : ℤ) : ℝ) (t.c a0 * w.c a0) := Den.int 1 _
    have := h1.sub dXY'
    have e : v a2 = ((1 : ℤ) : ℝ) - (v a0 + v a1) := by push_cast; linarith
    rw [e]; exact this
  refine ⟨t.c a0 * w.c a0, by positivity, ?_, triden_of_abc a0 a1 a2 h01 h02 h12 dX' dY' dZ'⟩
  calc t.c a0 * w.c a0 ≤ 4 * 8 := Nat.mul_le_mul hpi4 hwb
    _ ≤ 50 := by norm_num

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.lemma12_A_core
