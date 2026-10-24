-- Draft/LaczFormal4i.lean -- Laczkovich, DCG 19 (1998), Lemmas 12/13: TOOLS in the minimal-system framework (`LaczFormal4f`):
--   `Den r m`           : m * r is an integer (m is a common denominator of r);   `Den.dvd`, `Den.add`, `Den.sub`, `Den.of_lin`, `Den.one`, ...;   `TriDen v d` : d is a common denominator of v 0, v 1, v 2.
--   `delete_fail`       : in a system of minimal N, deleting rows `old` whose column sums are all d > 0 destroys (iv): there is a pair l != l' on which every remaining row (corner or interior) agrees
--                         (the printed "since N was minimal, (iv) does not remain true: one of p_k = q_k, p_k = r_k, q_k = r_k holds for every k != i, j").
--   `exists_row_pos`    : if N is larger than the contribution of the corners and of the excluded rows, some other interior row has a positive coefficient at l.
--   `coord_le`          : c_l <= 2 m for every row when v_l >= 1/m (corner values < 2, interior values <= 2).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Lemmas 12, 13 proofs), Beeson, Beeson-Zhang.
import Erdos634.Draft.LaczFormal4h

open scoped BigOperators Classical

namespace Erdos634.Draft.LaczFormal4

set_option maxHeartbeats 1600000

/-- `m` is a common denominator of `r`. -/
def Den (r : ℝ) (m : ℕ) : Prop := ∃ z : ℤ, (m : ℝ) * r = z

/-- `d` is a common denominator of the three numbers `v 0, v 1, v 2`. -/
def TriDen (v : Fin 3 → ℝ) (d : ℕ) : Prop := ∀ l, Den (v l) d

theorem Den.dvd {r : ℝ} {m m' : ℕ} (h : Den r m) (hd : m ∣ m') : Den r m' := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨k, rfl⟩ := hd
  exact ⟨z * k, by push_cast; rw [mul_comm (m : ℝ) k, mul_assoc, hz]; ring⟩

theorem Den.add {r s : ℝ} {m : ℕ} (hr : Den r m) (hs : Den s m) : Den (r + s) m := by
  obtain ⟨z, hz⟩ := hr; obtain ⟨w, hw⟩ := hs
  exact ⟨z + w, by push_cast; rw [mul_add, hz, hw]⟩

theorem Den.sub {r s : ℝ} {m : ℕ} (hr : Den r m) (hs : Den s m) : Den (r - s) m := by
  obtain ⟨z, hz⟩ := hr; obtain ⟨w, hw⟩ := hs
  exact ⟨z - w, by push_cast; rw [mul_sub, hz, hw]⟩

theorem Den.int (z : ℤ) (m : ℕ) : Den (z : ℝ) m := ⟨m * z, by push_cast; ring⟩

theorem Den.mul_int {r : ℝ} {m : ℕ} (hr : Den r m) (c : ℤ) : Den ((c : ℝ) * r) m := by
  obtain ⟨z, hz⟩ := hr
  exact ⟨c * z, by push_cast; rw [mul_left_comm, hz]⟩

/-- From `a r + b s = c` (`a > 0` natural, `b c` integers) and a denominator of `s`, a denominator of `r`. -/
theorem Den.of_lin {r s : ℝ} {m : ℕ} (a : ℕ) (ha : 0 < a) (b c : ℤ) (hs : Den s m)
    (h : (a : ℝ) * r + b * s = c) : Den r (m * a) := by
  obtain ⟨z, hz⟩ := hs
  refine ⟨m * c - b * z, ?_⟩
  have h1 : (a : ℝ) * r = c - b * s := by linarith
  push_cast
  calc (m : ℝ) * a * r = m * ((a : ℝ) * r) := by ring
    _ = m * (c - b * s) := by rw [h1]
    _ = m * c - b * (m * s) := by ring
    _ = m * c - b * z := by rw [hz]

theorem triden_of_abc {v : Fin 3 → ℝ} {d : ℕ} (a0 a1 a2 : Fin 3) (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2)
    (h0 : Den (v a0) d) (h1 : Den (v a1) d) (h2 : Den (v a2) d) : TriDen v d := by
  intro l
  rcases cases3' a0 a1 a2 l h01 h02 h12 with rfl | rfl | rfl
  exacts [h0, h1, h2]

namespace MSys

variable {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ}

theorem delete_fail (S : MSys n a v) (hmin : S.IsMin) (old : Multiset Row) (hold : old ≤ S.rows) (d : ℕ) (hd0 : 0 < d)
    (hd : ∀ l, (old.map (fun t => t.c l)).sum = d) :
    ∃ l l' : Fin 3, l ≠ l' ∧ (∀ i, S.cc i l = S.cc i l') ∧ ∀ w ∈ S.rows - old, w.c l = w.c l' := by
  by_contra hcon
  push Not at hcon
  refine S.not_replace_of_min hmin old 0 hold (by simp) d hd0 (fun l => by simp [hd l]) ?_
  intro l l' hll
  by_cases hc : ∃ i, S.cc i l ≠ S.cc i l'
  · exact Or.inl hc
  · push Not at hc
    obtain ⟨w, hw, hne⟩ := hcon l l' hll hc
    exact Or.inr ⟨w, by simpa using hw, hne⟩

theorem exists_row_pos (S : MSys n a v) (l : Fin 3) (B : ℕ) (hB : ∀ i, S.cc i l ≤ B) (excl : Multiset Row) (hex : excl ≤ S.rows)
    (hN : n * B + (excl.map (fun t => t.c l)).sum < S.N) : ∃ w ∈ S.rows - excl, 0 < w.c l := by
  by_contra hcon
  push Not at hcon
  have h0 : ((S.rows - excl).map (fun t => t.c l)).sum = 0 := by
    apply Multiset.sum_eq_zero
    intro k hk
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hk
    have := hcon w hw
    omega
  have hsplit : (S.rows.map (fun t => t.c l)).sum = ((S.rows - excl).map (fun t => t.c l)).sum + (excl.map (fun t => t.c l)).sum := by
    conv_lhs => rw [← tsub_add_cancel_of_le hex]
    simp [Multiset.map_add, Multiset.sum_add]
  have hcol := S.col_eq l
  have hsc : ∑ i, S.cc i l ≤ n * B := by
    calc ∑ i, S.cc i l ≤ ∑ _i : Fin n, B := Finset.sum_le_sum (fun i _ => hB i)
      _ = n * B := by simp
  omega

end MSys

/-- Every coefficient is at most `2 m` when `v l ≥ 1/m` (corner values `< 2`, interior values `≤ 2`). -/
theorem coord_le_corner {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ} (hv : ∀ l, 0 < v l) (hcor : ∀ i, a i < 2)
    (S : MSys n a v) (l : Fin 3) (m : ℕ) (hm : 0 < m) (hl : 1 / (m : ℝ) ≤ v l) (i : Fin n) : S.cc i l ≤ 2 * m := by
  have hnn : ∀ k : Fin 3, 0 ≤ (S.cc i k : ℝ) * v k := fun k => mul_nonneg (Nat.cast_nonneg _) (hv k).le
  have hle : (S.cc i l : ℝ) * v l ≤ 2 := by
    have hsum : ∑ k, (S.cc i k : ℝ) * v k ≤ 2 := by
      rcases S.hc i with h | h <;> linarith [hcor i]
    have := Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ l)
    linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : (S.cc i l : ℝ) * (1 / m) ≤ 2 := le_trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)) hle
  have h3 : (S.cc i l : ℝ) ≤ 2 * m := by
    have := mul_le_mul_of_nonneg_right h2 hmr.le
    field_simp at this
    linarith
  exact_mod_cast h3

theorem coord_le_row {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ} (hv : ∀ l, 0 < v l)
    (S : MSys n a v) (l : Fin 3) (m : ℕ) (hm : 0 < m) (hl : 1 / (m : ℝ) ≤ v l) (w : Row) (hw : w ∈ S.rows) : w.c l ≤ 2 * m := by
  obtain ⟨hweq, hb⟩ := S.hrows w hw
  have hnn : ∀ k : Fin 3, 0 ≤ (w.c k : ℝ) * v k := fun k => mul_nonneg (Nat.cast_nonneg _) (hv k).le
  have hb2 : (w.b : ℝ) ≤ 2 := by rcases hb with h | h <;> simp [h]
  have hle : (w.c l : ℝ) * v l ≤ 2 := by
    have := Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ l)
    unfold Row.sum at hweq
    linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : (w.c l : ℝ) * (1 / m) ≤ 2 := le_trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)) hle
  have h3 : (w.c l : ℝ) ≤ 2 * m := by
    have := mul_le_mul_of_nonneg_right h2 hmr.le
    field_simp at this
    linarith
  exact_mod_cast h3

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.MSys.delete_fail
#print axioms Erdos634.Draft.LaczFormal4.MSys.exists_row_pos
#print axioms Erdos634.Draft.LaczFormal4.coord_le_corner
