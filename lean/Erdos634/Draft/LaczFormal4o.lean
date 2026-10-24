-- Draft/LaczFormal4o.lean -- Laczkovich, DCG 19 (1998), LEMMA 13: counting tools, and the case  z > 2/3  of the proof, formal.
--   `sum_ite_eq`, `sum_split`, `exists_small` (a counting form of "there must be an index with 0 < p_i <= 8"), `pair_le`, `D3_abs_norm`.
--   `lemma13_a` : x,y,z > 0 with x+y+z = 1, z > 2/3, minimal system, N > 120 n, n >= 1  ==>  x, y, z rational with common denominator <= 64.
--   (printed: R1 = {i > n : p_i, r_i > 0}, R2 = {i > n : q_i, r_i > 0}; r_i <= 2; p_i >= 3 r_i / 2 on R1; |R1|, |R2| >= N/8; indices i in R1, j in R2 with p_i, q_j <= 8; Lemma 12 with |D_ij| < 100.)
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Lemma 13), Beeson, Beeson-Zhang.
import Erdos634.Draft.LaczFormal4n

open scoped BigOperators Classical

namespace Erdos634.Draft.LaczFormal4

set_option maxHeartbeats 3200000

theorem sum_ite_eq (M : Multiset Row) (pr : Row → Prop) [DecidablePred pr] (f : Row → ℕ) :
    (M.map (fun w => if pr w then f w else 0)).sum = ((M.filter pr).map f).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases h : pr a
    · simp [Multiset.filter_cons, h, ih]
    · simp [Multiset.filter_cons, h, ih]

theorem sum_filter_le (M : Multiset Row) (pr : Row → Prop) [DecidablePred pr] (f : Row → ℕ) :
    ((M.filter pr).map f).sum ≤ (M.map f).sum := by
  rw [← sum_ite_eq]
  exact Multiset.sum_map_le_sum_map _ _ (fun w _ => by by_cases h : pr w <;> simp [h])

theorem sum_split (M : Multiset Row) (pr : Row → Prop) [DecidablePred pr] (f : Row → ℕ) :
    (M.map f).sum = ((M.filter pr).map f).sum + ((M.filter (fun w => ¬ pr w)).map f).sum := by
  conv_lhs => rw [← Multiset.filter_add_not pr M]
  simp [Multiset.map_add, Multiset.sum_add]

theorem pair_le {rows : Multiset Row} {t u : Row} (ht : t ∈ rows) (hu : u ∈ rows) (hne : t ≠ u) :
    ({t, u} : Multiset Row) ≤ rows := by
  rw [Multiset.le_iff_count]
  intro w
  have h1 := Multiset.count_pos.2 ht
  have h2 := Multiset.count_pos.2 hu
  by_cases hw : w = t
  · subst hw
    have : Multiset.count w ({w, u} : Multiset Row) = 1 := by simp [Multiset.count_cons, Multiset.count_singleton, hne]
    omega
  · by_cases hwu : w = u
    · subst hwu
      have : Multiset.count w ({t, w} : Multiset Row) = 1 := by simp [Multiset.count_cons, Multiset.count_singleton, hne.symm, hw]
      omega
    · have : Multiset.count w ({t, u} : Multiset Row) = 0 := by simp [Multiset.count_cons, Multiset.count_singleton, hw, hwu]
      omega

/-- Counting: if `f <= A` on `M`, `sum g <= G` and `A G < (B+1) sum f`, some element has `g <= B`. -/
theorem exists_small (M : Multiset Row) (f g : Row → ℕ) (A B G : ℕ) (hfA : ∀ w ∈ M, f w ≤ A)
    (hG : (M.map g).sum ≤ G) (hcont : A * G < (B + 1) * (M.map f).sum) : ∃ w ∈ M, g w ≤ B := by
  by_contra hcon
  push Not at hcon
  have h1 : M.card • (B + 1) ≤ (M.map g).sum := by
    have := Multiset.card_nsmul_le_sum (s := M.map g) (a := B + 1) (by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hx
      exact hcon w hw)
    simpa using this
  have h2 : (M.map f).sum ≤ M.card • A := by
    have := Multiset.sum_le_card_nsmul (M.map f) A (by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hx
      exact hfA w hw)
    simpa using this
  simp only [smul_eq_mul] at h1 h2
  nlinarith

theorem D3_abs_norm (t u : Row) (a0 a1 a2 : Fin 3) (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2)
    (ht1 : t.c a1 = 0) (hu0 : u.c a0 = 0) :
    D3 t u = (t.c a2 : ℤ) * u.c a1 + t.c a0 * u.c a2 - t.c a0 * u.c a1 ∨
    D3 t u = -((t.c a2 : ℤ) * u.c a1 + t.c a0 * u.c a2 - t.c a0 * u.c a1) := by
  unfold D3
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> simp at h01 h02 h12 <;> simp at ht1 hu0 ⊢ <;>
    simp [ht1, hu0] <;> first | (left; ring1) | (right; ring1)

theorem row_mul_le {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ} (hv : ∀ l, 0 < v l) (S : MSys n a v) (l : Fin 3) (w : Row) (hw : w ∈ S.rows) :
    (w.c l : ℝ) * v l ≤ 2 := by
  obtain ⟨hweq, hb⟩ := S.hrows w hw
  have hnn : ∀ k : Fin 3, 0 ≤ (w.c k : ℝ) * v k := fun k => mul_nonneg (Nat.cast_nonneg _) (hv k).le
  have hb2 : (w.b : ℝ) ≤ 2 := by rcases hb with h | h <;> simp [h]
  have := Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ l)
  unfold Row.sum at hweq
  linarith

theorem cor_mul_le {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ} (hv : ∀ l, 0 < v l) (hcor : ∀ i, a i < 2) (S : MSys n a v) (l : Fin 3) (i : Fin n) :
    (S.cc i l : ℝ) * v l ≤ 2 := by
  have hnn : ∀ k : Fin 3, 0 ≤ (S.cc i k : ℝ) * v k := fun k => mul_nonneg (Nat.cast_nonneg _) (hv k).le
  have hsum : ∑ k, (S.cc i k : ℝ) * v k ≤ 2 := by
    rcases S.hc i with h | h <;> linarith [hcor i]
  have := Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ l)
  linarith

theorem corner_sum_le {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ} (S : MSys n a v) (l : Fin 3) (B : ℕ) (hB : ∀ i, S.cc i l ≤ B) :
    ∑ i, S.cc i l ≤ n * B := by
  calc ∑ i, S.cc i l ≤ ∑ _i : Fin n, B := Finset.sum_le_sum (fun i _ => hB i)
    _ = n * B := by simp

/-- Rows with `p, r > 0` (zero at b1): `3 r <= 2 p` when `z > 2/3` (the printed "p_i >= 3 r_i / 2"). -/
theorem p32 {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ} (hv : ∀ l, 0 < v l) (S : MSys n a v) (b0 b1 b2 : Fin 3)
    (d01 : b0 ≠ b1) (d02 : b0 ≠ b2) (d12 : b1 ≠ b2) (hs' : v b0 + v b1 + v b2 = 1) (hz : 2 / 3 < v b2)
    (w : Row) (hw : w ∈ S.rows) (hp : 0 < w.c b0) (hr : 0 < w.c b2) (hz1 : w.c b1 = 0) (hr2 : w.c b2 ≤ 2) :
    3 * w.c b2 ≤ 2 * w.c b0 := by
  obtain ⟨hweq, hb⟩ := S.hrows w hw
  unfold Row.sum at hweq
  rw [sum3' (fun l => (w.c l : ℝ) * v l) b0 b1 b2 d01 d02 d12, hz1] at hweq
  simp only [Nat.cast_zero, zero_mul, add_zero] at hweq
  have hx := hv b0
  have hy := hv b1
  by_contra hcon
  push Not at hcon
  have hpr : w.c b0 ≤ w.c b2 := by omega
  have hcases : (w.c b0 = 1 ∧ w.c b2 = 1) ∨ (w.c b0 = 1 ∧ w.c b2 = 2) ∨ (w.c b0 = 2 ∧ w.c b2 = 2) := by omega
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hweq <;> push_cast at hweq <;>
    rcases hb with hb | hb <;> rw [hb] at hweq <;> push_cast at hweq <;> nlinarith

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.D3_abs_norm
#print axioms Erdos634.Draft.LaczFormal4.p32
