-- Draft/LaczFormal4h.lean -- Laczkovich, DCG 19 (1998), LEMMA 11 for a system of minimal N (see `LaczFormal4g` for the arithmetic, `LaczFormal4f` for the framework):
--   `lemma11` : S minimal, x,y,z > 0, x+y+z = 1, t,u two interior rows with  (every coordinate used by t or u)  and  (some coordinate used by both),  D_tu = 0   ==>   p_t+p_u = q_t+q_u = r_t+r_u.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Lemma 11), Beeson, Beeson-Zhang.
import Erdos634.Draft.LaczFormal4g

open scoped BigOperators Classical

namespace Erdos634.Draft.LaczFormal4

set_option maxHeartbeats 1600000

/-- The determinant `D_ij` of the printed (6), for the coefficient vectors of two rows. -/
def D3 (t u : Row) : ℤ :=
  ((t.c 1 : ℤ) * u.c 2 - t.c 2 * u.c 1) - (t.c 0 * u.c 2 - t.c 2 * u.c 0) + (t.c 0 * u.c 1 - t.c 1 * u.c 0)

theorem sum3' {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) (a b l : Fin 3) (h1 : a ≠ b) (h2 : a ≠ l) (h3 : b ≠ l) :
    ∑ i, f i = f a + f b + f l := by
  fin_cases a <;> fin_cases b <;> fin_cases l <;> simp at h1 h2 h3 <;> simp [Fin.sum_univ_three] <;> abel

theorem cases3' (a b l x : Fin 3) (h1 : a ≠ b) (h2 : a ≠ l) (h3 : b ≠ l) : x = a ∨ x = b ∨ x = l := by
  revert a b l x; decide

theorem D3_norm (t u : Row) (a0 a1 a2 : Fin 3) (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2)
    (hD : D3 t u = 0) (ht1 : t.c a1 = 0) (hu0 : u.c a0 = 0) :
    (t.c a2 : ℤ) * u.c a1 + t.c a0 * u.c a2 = t.c a0 * u.c a1 := by
  unfold D3 at hD
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> simp at h01 h02 h12 <;> simp at ht1 hu0 ⊢ <;>
    simp [ht1, hu0] at hD ⊢ <;> nlinarith [hD]

/-- Lemma 11 in normalised coordinates `(a0, a1, a2)`: rows `t = (p,0,r)`, `u = (0,q,r)`. -/
theorem lemma11_norm {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ} (hv : ∀ l, 0 < v l) (hs : v 0 + v 1 + v 2 = 1)
    (S : MSys n a v) (hmin : S.IsMin) (a0 a1 a2 : Fin 3) (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2)
    (t u : Row) (htu : ({t, u} : Multiset Row) ≤ S.rows)
    (ht1 : t.c a1 = 0) (hu0 : u.c a0 = 0) (htp : 0 < t.c a0) (htr : 0 < t.c a2) (huq : 0 < u.c a1) (hur : 0 < u.c a2)
    (hD : D3 t u = 0) : t.c a0 = u.c a1 ∧ t.c a0 = t.c a2 + u.c a2 := by
  have htm : t ∈ S.rows := Multiset.mem_of_le htu (by simp)
  have hum : u ∈ S.rows := Multiset.mem_of_le htu (by simp)
  obtain ⟨hteq, hbt⟩ := S.hrows t htm
  obtain ⟨hueq, hbu⟩ := S.hrows u hum
  unfold Row.sum at hteq hueq
  rw [sum3' (fun l => (t.c l : ℝ) * v l) a0 a1 a2 h01 h02 h12, ht1] at hteq
  rw [sum3' (fun l => (u.c l : ℝ) * v l) a0 a1 a2 h01 h02 h12, hu0] at hueq
  simp only [Nat.cast_zero, zero_mul, add_zero, zero_add] at hteq hueq
  have hs' : v a0 + v a1 + v a2 = 1 := by rw [← sum3' v a0 a1 a2 h01 h02 h12, Fin.sum_univ_three]; exact hs
  have hD' := D3_norm t u a0 a1 a2 h01 h02 h12 hD ht1 hu0
  have key := core11 (v a0) (v a1) (v a2) (hv a0) (hv a1) (hv a2) hs' (t.c a0) (t.c a2) t.b (u.c a1) (u.c a2) u.b
    htp htr huq hur hbt hbu hteq hueq (by linarith)
  rcases key with ⟨e1, e2⟩ | ⟨cx, cy, cz, d, b', hd, hxy, hxz, hyz, e0, e1, e2, hb', hR⟩
  · exact ⟨e1, e2⟩
  · exfalso
    set R : Row := ⟨fun l => if l = a0 then cx else if l = a1 then cy else cz, b'⟩ with hRdef
    have hRa0 : R.c a0 = cx := by simp [hRdef]
    have hRa1 : R.c a1 = cy := by simp [hRdef, h01.symm]
    have hRa2 : R.c a2 = cz := by simp [hRdef, h02.symm, h12.symm]
    refine S.not_replace_of_min hmin {t, u} {R} htu ?_ d hd ?_ ?_
    · intro w hw
      rw [Multiset.mem_singleton] at hw
      subst hw
      refine ⟨?_, hb'⟩
      unfold Row.sum
      rw [sum3' (fun l => (R.c l : ℝ) * v l) a0 a1 a2 h01 h02 h12, hRa0, hRa1, hRa2]
      exact hR
    · intro l
      rcases cases3' a0 a1 a2 l h01 h02 h12 with rfl | rfl | rfl
      · simp [hRa0, hu0]; omega
      · simp [hRa1, ht1]; omega
      · simp [hRa2]; omega
    · intro l l' hll
      right
      refine ⟨R, by simp, ?_⟩
      rcases cases3' a0 a1 a2 l h01 h02 h12 with e | e | e <;>
        rcases cases3' a0 a1 a2 l' h01 h02 h12 with e' | e' | e' <;>
        rw [e, e'] at hll ⊢ <;>
        first
        | exact absurd rfl hll
        | (simp only [hRa0, hRa1, hRa2]; first | exact hxy | exact hxz | exact hyz | exact hxy.symm | exact hxz.symm | exact hyz.symm)

/-- **Laczkovich DCG 19 (1998), Lemma 11.**  Printed: `i, j > n`, `min(max(p_i,p_j), max(q_i,q_j), max(r_i,r_j)) > 0`, `max(min(p_i,p_j), min(q_i,q_j), min(r_i,r_j)) > 0`,
`D_ij = 0` => `p_i + p_j = q_i + q_j = r_i + r_j`; for a system of minimal N. -/
theorem lemma11 {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ} (hv : ∀ l, 0 < v l) (hs : v 0 + v 1 + v 2 = 1)
    (S : MSys n a v) (hmin : S.IsMin) (t u : Row) (htu : ({t, u} : Multiset Row) ≤ S.rows)
    (h1 : ∀ l, 0 < t.c l ∨ 0 < u.c l) (h2 : ∃ l, 0 < t.c l ∧ 0 < u.c l) (hD : D3 t u = 0) :
    t.c 0 + u.c 0 = t.c 1 + u.c 1 ∧ t.c 1 + u.c 1 = t.c 2 + u.c 2 := by
  have htm : t ∈ S.rows := Multiset.mem_of_le htu (by simp)
  have hum : u ∈ S.rows := Multiset.mem_of_le htu (by simp)
  have hz0 : ∃ m, t.c m = 0 := by
    rcases min_zero hv hs S hmin t htm with h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  have hz1 : ∃ m, u.c m = 0 := by
    rcases min_zero hv hs S hmin u hum with h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  obtain ⟨m1, hm1⟩ := hz0
  obtain ⟨m2, hm2⟩ := hz1
  obtain ⟨ls, hlt, hlu⟩ := h2
  have d1 : ls ≠ m1 := by rintro rfl; omega
  have d2 : ls ≠ m2 := by rintro rfl; omega
  have d3 : m2 ≠ m1 := by
    rintro rfl
    rcases h1 m2 with h | h <;> omega
  have hu1 : 0 < u.c m1 := by rcases h1 m1 with h | h <;> omega
  have ht2 : 0 < t.c m2 := by rcases h1 m2 with h | h <;> omega
  have key := lemma11_norm hv hs S hmin m2 m1 ls d3 d2.symm d1.symm t u htu hm1 hm2 ht2 hlt hu1 hlu hD
  obtain ⟨k1, k2⟩ := key
  have val : ∀ l, t.c l + u.c l = t.c m2 := by
    intro l
    rcases cases3' m2 m1 ls l d3 d2.symm d1.symm with rfl | rfl | rfl
    · omega
    · omega
    · omega
  constructor
  · rw [val 0, val 1]
  · rw [val 1, val 2]

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.lemma11
