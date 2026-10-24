-- Draft/LaczFormal4n.lean -- Laczkovich, DCG 19 (1998), LEMMA 12, formal (in the `MSys` framework of `LaczFormal4f`):
--   `lemma12` : S a system of minimal N (corner values a_i < 2, x,y,z > 0, x+y+z = 1) with N > 8n+16, and t, u two interior rows such that every coordinate is used by t or u
--               (min(max(p_i,p_j), max(q_i,q_j), max(r_i,r_j)) > 0).  Then x, y, z are rational with a common denominator d <= max(|D_ij|, 50).
--   Route (printed): D != 0: Cramer.  D = 0: disjoint supports (rows (p,0,0), (0,q,r), q = r): `lemma12_A`;  common coordinate: Lemma 11 (`lemma11_norm`) then `lemma12_B` (Cases I, II, III).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Lemma 12), Beeson, Beeson-Zhang.
import Erdos634.Draft.LaczFormal4m
import Erdos634.Draft.LaczFormalLem32

open scoped BigOperators Classical

namespace Erdos634.Draft.LaczFormal4

set_option maxHeartbeats 3200000

theorem den_of_int_mul {x : ℝ} {D z : ℤ} (hD : D ≠ 0) (h : (D : ℝ) * x = z) : Den x D.natAbs := by
  rcases Int.natAbs_eq D with hd | hd
  · refine ⟨z, ?_⟩
    have e : ((D.natAbs : ℕ) : ℝ) = (D : ℝ) := by
      have h' : (((D.natAbs : ℕ) : ℤ) : ℝ) = (D : ℝ) := by
        have : ((D.natAbs : ℕ) : ℤ) = D := by omega
        rw [this]
      simpa using h'
    rw [e]; exact h
  · refine ⟨-z, ?_⟩
    have e : ((D.natAbs : ℕ) : ℝ) = -(D : ℝ) := by
      have h' : (((D.natAbs : ℕ) : ℤ) : ℝ) = ((-D : ℤ) : ℝ) := by
        have : ((D.natAbs : ℕ) : ℤ) = -D := by omega
        rw [this]
      simpa using h'
    rw [e]; push_cast; linarith

theorem D3_swap (t u : Row) : D3 u t = - D3 t u := by unfold D3; ring

theorem exists_third : ∀ m1 m2 : Fin 3, m1 ≠ m2 → ∃ m3 : Fin 3, m3 ≠ m1 ∧ m3 ≠ m2 := by decide

/-- Cramer: `D_ij != 0` gives the common denominator `|D_ij|`. -/
theorem triden_of_det {v : Fin 3 → ℝ} (hs : v 0 + v 1 + v 2 = 1) (t u : Row) (ht : t.sum v = t.b) (hu : u.sum v = u.b)
    (hD : D3 t u ≠ 0) : TriDen v (D3 t u).natAbs := by
  unfold Row.sum at ht hu
  rw [Fin.sum_univ_three] at ht hu
  have hdet : D3 t u = Erdos634.Draft.LaczFormal.detD (t.c 0) (t.c 1) (t.c 2) (u.c 0) (u.c 1) (u.c 2) := rfl
  have h0 := Erdos634.Draft.LaczFormal.cramer_alpha (α := v 0) (β := v 1) (γ := v 2) (π' := 1) (δi := t.b) (δj := u.b)
    (pi := t.c 0) (qi := t.c 1) (ri := t.c 2) (pj := u.c 0) (qj := u.c 1) (rj := u.c 2) hs (by push_cast; linarith) (by push_cast; linarith)
  have h1 := Erdos634.Draft.LaczFormal.cramer_beta (α := v 0) (β := v 1) (γ := v 2) (π' := 1) (δi := t.b) (δj := u.b)
    (pi := t.c 0) (qi := t.c 1) (ri := t.c 2) (pj := u.c 0) (qj := u.c 1) (rj := u.c 2) hs (by push_cast; linarith) (by push_cast; linarith)
  have h2 := Erdos634.Draft.LaczFormal.cramer_gamma (α := v 0) (β := v 1) (γ := v 2) (π' := 1) (δi := t.b) (δj := u.b)
    (pi := t.c 0) (qi := t.c 1) (ri := t.c 2) (pj := u.c 0) (qj := u.c 1) (rj := u.c 2) hs (by push_cast; linarith) (by push_cast; linarith)
  rw [← hdet] at h0 h1 h2
  intro l
  rcases (by decide : ∀ l : Fin 3, l = 0 ∨ l = 1 ∨ l = 2) l with rfl | rfl | rfl
  · exact den_of_int_mul hD (z := ((t.c 1 : ℤ) * u.c 2 - t.c 2 * u.c 1) * 1 + ((u.c 1 : ℤ) - u.c 2) * t.b + ((t.c 2 : ℤ) - t.c 1) * u.b)
      (by rw [h0]; push_cast; ring)
  · exact den_of_int_mul hD (z := (-((t.c 0 : ℤ) * u.c 2 - t.c 2 * u.c 0)) * 1 + ((u.c 2 : ℤ) - u.c 0) * t.b + ((t.c 0 : ℤ) - t.c 2) * u.b)
      (by rw [h1]; push_cast; ring)
  · exact den_of_int_mul hD (z := ((t.c 0 : ℤ) * u.c 1 - t.c 1 * u.c 0) * 1 + ((u.c 0 : ℤ) - u.c 1) * t.b + ((t.c 1 : ℤ) - t.c 0) * u.b)
      (by rw [h2]; push_cast; ring)

/-- **Laczkovich DCG 19 (1998), Lemma 12.** -/
theorem lemma12 {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ} (hv : ∀ l, 0 < v l) (hs : v 0 + v 1 + v 2 = 1) (hcor : ∀ i, a i < 2)
    (S : MSys n a v) (hmin : S.IsMin) (hN : 8 * n + 16 < S.N) (t u : Row) (htu : ({t, u} : Multiset Row) ≤ S.rows)
    (h1 : ∀ l, 0 < t.c l ∨ 0 < u.c l) :
    ∃ d : ℕ, 0 < d ∧ d ≤ max (D3 t u).natAbs 50 ∧ TriDen v d := by
  have htm : t ∈ S.rows := Multiset.mem_of_le htu (by simp)
  have hum : u ∈ S.rows := Multiset.mem_of_le htu (by simp)
  by_cases hD : D3 t u = 0
  · have hz0 : ∃ m, t.c m = 0 := by
      rcases min_zero hv hs S hmin t htm with h | h | h
      exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
    have hz1 : ∃ m, u.c m = 0 := by
      rcases min_zero hv hs S hmin u hum with h | h | h
      exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
    obtain ⟨m1, hm1⟩ := hz0
    obtain ⟨m2, hm2⟩ := hz1
    have hu1 : 0 < u.c m1 := by rcases h1 m1 with h | h <;> omega
    have ht2 : 0 < t.c m2 := by rcases h1 m2 with h | h <;> omega
    have d3 : m2 ≠ m1 := by rintro rfl; omega
    by_cases hcom : ∃ l, 0 < t.c l ∧ 0 < u.c l
    · obtain ⟨ls, hlt, hlu⟩ := hcom
      have d1 : ls ≠ m1 := by rintro rfl; omega
      have d2 : ls ≠ m2 := by rintro rfl; omega
      have key := lemma11_norm hv hs S hmin m2 m1 ls d3 d2.symm d1.symm t u htu hm1 hm2 ht2 hlt hu1 hlu hD
      obtain ⟨d, hd0, hd50, hden⟩ := lemma12_B hv hs hcor S hmin hN m2 m1 ls d3 d2.symm d1.symm t u htu hm1 hm2 ht2 hlt hu1 hlu key.1 key.2
      exact ⟨d, hd0, le_trans hd50 (le_max_right _ _), hden⟩
    · push Not at hcom
      obtain ⟨m3, h31, h32⟩ := exists_third m2 m1 d3
      rcases h1 m3 with hp | hp
      · -- t positive at m2, m3; u singleton at m1
        have hum3 : u.c m3 = 0 := by have := hcom m3 hp; omega
        have hD' : D3 u t = 0 := by rw [D3_swap, hD]; norm_num
        have hD2 := D3_norm u t m1 m2 m3 d3.symm (Ne.symm h32) (Ne.symm h31) hD' hm2 hm1
        have hqr : t.c m2 = t.c m3 := by
          rw [hum3] at hD2
          have : (u.c m1 : ℤ) * (t.c m3 - t.c m2) = 0 := by push_cast at hD2; linarith
          have := (mul_eq_zero.1 this).resolve_left (by exact_mod_cast hu1.ne')
          omega
        have hcomm : ({u, t} : Multiset Row) = {t, u} := Multiset.pair_comm u t
        obtain ⟨d, hd0, hd50, hden⟩ := lemma12_A hv hs hcor S hmin hN m1 m2 m3 d3.symm (Ne.symm h32) (Ne.symm h31) u t
          (by rw [hcomm]; exact htu) hm2 hum3 hu1 hm1 ht2 hp hqr
        exact ⟨d, hd0, le_trans hd50 (le_max_right _ _), hden⟩
      · -- u positive at m1, m3; t singleton at m2
        have htm3 : t.c m3 = 0 := by by_contra hc; have := hcom m3 (Nat.pos_of_ne_zero hc); omega
        have hD2 := D3_norm t u m2 m1 m3 d3 (Ne.symm h31) (Ne.symm h32) hD hm1 hm2
        have hqr : u.c m1 = u.c m3 := by
          rw [htm3] at hD2
          have : (t.c m2 : ℤ) * (u.c m3 - u.c m1) = 0 := by push_cast at hD2; linarith
          have := (mul_eq_zero.1 this).resolve_left (by exact_mod_cast ht2.ne')
          omega
        obtain ⟨d, hd0, hd50, hden⟩ := lemma12_A hv hs hcor S hmin hN m2 m1 m3 d3 (Ne.symm h31) (Ne.symm h32) t u htu hm1 htm3 ht2 hm2 hu1 hp hqr
        exact ⟨d, hd0, le_trans hd50 (le_max_right _ _), hden⟩
  · obtain ⟨ht, -⟩ := S.hrows t htm
    obtain ⟨hu, -⟩ := S.hrows u hum
    refine ⟨(D3 t u).natAbs, Int.natAbs_pos.2 hD, le_max_left _ _, triden_of_det hs t u ht hu hD⟩

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.lemma12
