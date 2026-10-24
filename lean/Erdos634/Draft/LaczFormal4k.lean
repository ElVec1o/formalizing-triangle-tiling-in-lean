-- Draft/LaczFormal4k.lean -- Laczkovich, DCG 19 (1998), LEMMA 12, case A (disjoint supports): the full case, formal.
--   `repl_contra`  : two rows equal on (a1,a2) replaced by one row R that differs on (a0,a1) and (a0,a2) lowering all column sums by d > 0 contradicts minimality (iv survives).
--   `lemma12_A`    : rows t = (p,0,0), u = (0,q,r) (a0,a1,a2), D = 0 (q = r): x,y,z rational with denominator <= 50 (printed: <= max(|D|, 50)).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Lemma 12), Beeson, Beeson-Zhang.
import Erdos634.Draft.LaczFormal4j

open scoped BigOperators Classical

namespace Erdos634.Draft.LaczFormal4

set_option maxHeartbeats 3200000

theorem hiv_R {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ} (S : MSys n a v) (a0 a1 a2 : Fin 3) (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2)
    (t u R : Row) (hte : t.c a1 = t.c a2) (hue : u.c a1 = u.c a2) (hR01 : R.c a0 ≠ R.c a1) (hR02 : R.c a0 ≠ R.c a2) (htu : ({t, u} : Multiset Row) ≤ S.rows) :
    ∀ l l', l ≠ l' → (∃ i, S.cc i l ≠ S.cc i l') ∨ ∃ w ∈ (S.rows - ({t, u} : Multiset Row)) + ({R} : Multiset Row), w.c l ≠ w.c l' := by
  have wit : ∀ l l', ((l = a1 ∧ l' = a2) ∨ (l = a2 ∧ l' = a1)) →
      (∃ i, S.cc i l ≠ S.cc i l') ∨ ∃ w ∈ (S.rows - ({t, u} : Multiset Row)) + ({R} : Multiset Row), w.c l ≠ w.c l' := by
    intro l l' hl
    have hll : l ≠ l' := by rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h12; exact h12.symm]
    rcases S.hiv l l' hll with h | ⟨w, hw, hne⟩
    · exact Or.inl h
    · right
      refine ⟨w, Multiset.mem_add.2 (Or.inl (mem_sub_pair hw ?_ ?_)), hne⟩
      · rintro rfl; apply hne; rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hte]
      · rintro rfl; apply hne; rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hue]
  have viaR : ∀ l l', R.c l ≠ R.c l' → ∃ w ∈ (S.rows - ({t, u} : Multiset Row)) + ({R} : Multiset Row), w.c l ≠ w.c l' :=
    fun l l' h => ⟨R, Multiset.mem_add.2 (Or.inr (Multiset.mem_singleton_self R)), h⟩
  intro l l' hll
  rcases cases3' a0 a1 a2 l h01 h02 h12 with e | e | e <;> rcases cases3' a0 a1 a2 l' h01 h02 h12 with e' | e' | e' <;>
    rw [e, e'] at hll ⊢
  · exact absurd rfl hll
  · exact Or.inr (viaR _ _ hR01)
  · exact Or.inr (viaR _ _ hR02)
  · exact Or.inr (viaR _ _ hR01.symm)
  · exact absurd rfl hll
  · exact wit _ _ (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (viaR _ _ hR02.symm)
  · exact wit _ _ (Or.inr ⟨rfl, rfl⟩)
  · exact absurd rfl hll

theorem repl_contra {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ} (S : MSys n a v) (hmin : S.IsMin) (a0 a1 a2 : Fin 3)
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (t u R : Row) (htu : ({t, u} : Multiset Row) ≤ S.rows)
    (hte : t.c a1 = t.c a2) (hue : u.c a1 = u.c a2) (hR : R.sum v = R.b ∧ (R.b = 1 ∨ R.b = 2))
    (hR01 : R.c a0 ≠ R.c a1) (hR02 : R.c a0 ≠ R.c a2) (d : ℕ) (hd0 : 0 < d) (hd : ∀ l, t.c l + u.c l = R.c l + d) : False := by
  refine S.not_replace_of_min hmin {t, u} {R} htu ?_ d hd0 ?_ (hiv_R S a0 a1 a2 h01 h02 h12 t u R hte hue hR01 hR02 htu)
  · intro w hw
    rw [Multiset.mem_singleton] at hw
    subst hw
    exact hR
  · intro l
    simp [hd l]

/-- **Lemma 12, case A** (disjoint supports). -/
theorem lemma12_A {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ} (hv : ∀ l, 0 < v l) (hs : v 0 + v 1 + v 2 = 1) (hcor : ∀ i, a i < 2)
    (S : MSys n a v) (hmin : S.IsMin) (hN : 8 * n + 16 < S.N) (a0 a1 a2 : Fin 3) (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2)
    (t u : Row) (htu : ({t, u} : Multiset Row) ≤ S.rows)
    (ht1 : t.c a1 = 0) (ht2 : t.c a2 = 0) (htp : 0 < t.c a0) (hu0 : u.c a0 = 0) (huq : 0 < u.c a1) (hur : 0 < u.c a2)
    (hqr : u.c a1 = u.c a2) :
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
  have hYZ : (u.c a1 : ℝ) * (v a1 + v a2) = u.b := by linarith
  by_cases hpq : t.c a0 = u.c a1
  · -- p_i = q_j: delete both rows
    have hdl : ∀ l, (({t, u} : Multiset Row).map (fun w => w.c l)).sum = t.c a0 := by
      intro l
      rw [pair_sum]
      rcases cases3' a0 a1 a2 l h01 h02 h12 with rfl | rfl | rfl <;> omega
    obtain ⟨l, l', hll, hc, hr⟩ := S.delete_fail hmin {t, u} htu (t.c a0) htp hdl
    -- the pair (a1, a2) cannot be the failing one
    have no12 : ¬ ((l = a1 ∧ l' = a2) ∨ (l = a2 ∧ l' = a1)) := by
      intro hl
      rcases S.hiv a1 a2 h12 with ⟨i, hi⟩ | ⟨w, hw, hne⟩
      · apply hi; rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hc i
        · exact (hc i).symm
      · have hwn : w ∈ S.rows - ({t, u} : Multiset Row) := by
          refine mem_sub_pair hw ?_ ?_
          · rintro rfl; apply hne; simp [ht1, ht2]
          · rintro rfl; apply hne; exact hqr
        have := hr w hwn
        apply hne
        rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact this
        · exact this.symm
    rcases cases3' a0 a1 a2 l h01 h02 h12 with e | e | e <;> rcases cases3' a0 a1 a2 l' h01 h02 h12 with e' | e' | e' <;>
      rw [e, e'] at hll hc hr no12
    · exact absurd rfl hll
    · exact lemma12_A_core hv hs hcor S hmin hN a0 a1 a2 h01 h02 h12 t u htu ht1 ht2 htp hu0 huq hur hqr hpq hc hr
    · -- pair (a0, a2): apply the core with a1 and a2 exchanged
      exact lemma12_A_core hv hs hcor S hmin hN a0 a2 a1 h02 h01 h12.symm t u htu ht2 ht1 htp hu0 hur huq hqr.symm
        (hpq.trans hqr) hc hr
    · exact lemma12_A_core hv hs hcor S hmin hN a0 a1 a2 h01 h02 h12 t u htu ht1 ht2 htp hu0 huq hur hqr hpq
        (fun i => (hc i).symm) (fun w hw => (hr w hw).symm)
    · exact absurd rfl hll
    · exact absurd (Or.inl ⟨rfl, rfl⟩) no12
    · exact lemma12_A_core hv hs hcor S hmin hN a0 a2 a1 h02 h01 h12.symm t u htu ht2 ht1 htp hu0 hur huq hqr.symm
        (hpq.trans hqr) (fun i => (hc i).symm) (fun w hw => (hr w hw).symm)
    · exact absurd (Or.inr ⟨rfl, rfl⟩) no12
    · exact absurd rfl hll
  · -- p_i != q_j: contradiction with minimality
    exfalso
    have E2r : (t.c a0 : ℝ) * u.c a1 = t.b * u.c a1 + u.b * t.c a0 := by
      have : (t.c a0 : ℝ) * (u.c a1) * (v a0 + v a1 + v a2) = (u.c a1 : ℝ) * ((t.c a0 : ℝ) * v a0) + (t.c a0 : ℝ) * ((u.c a1 : ℝ) * (v a1 + v a2)) := by ring
      rw [hs', hteq, hYZ] at this
      linarith
    have E2 : t.c a0 * u.c a1 = t.b * u.c a1 + u.b * t.c a0 := by exact_mod_cast E2r
    have hXr : (t.c a0 : ℝ) * v a0 = t.b := hteq
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · rcases arith_lt2 (t.c a0) (u.c a1) t.b u.b htp huq hbt hbu hlt E2 with ⟨hp, hb, hq, hb2⟩ | ⟨hp, hb, hq, hb2⟩
      · set R : Row := ⟨fun l => if l = a0 then 0 else 2, 1⟩ with hR
        have hR0 : R.c a0 = 0 := by simp [hR]
        have hR1 : R.c a1 = 2 := by simp [hR, h01.symm]
        have hR2 : R.c a2 = 2 := by simp [hR, h02.symm]
        refine repl_contra S hmin a0 a1 a2 h01 h02 h12 t u R htu (by omega) hqr ?_ (by omega) (by omega) 2 (by norm_num) ?_
        · refine ⟨?_, Or.inl rfl⟩
          unfold Row.sum
          rw [sum3' (fun l => (R.c l : ℝ) * v l) a0 a1 a2 h01 h02 h12, hR0, hR1, hR2]
          have : (u.c a1 : ℝ) = 4 := by exact_mod_cast hq
          have hb' : (u.b : ℝ) = 2 := by exact_mod_cast hb2
          rw [this, hb'] at hYZ
          show ((0 : ℕ) : ℝ) * v a0 + ((2 : ℕ) : ℝ) * v a1 + ((2 : ℕ) : ℝ) * v a2 = ((1 : ℕ) : ℝ)
          push_cast; linarith
        · intro l
          rcases cases3' a0 a1 a2 l h01 h02 h12 with e | e | e <;> rw [e]
          · omega
          · omega
          · omega
      · set R : Row := ⟨fun l => if l = a0 then 0 else 3, 1⟩ with hR
        have hR0 : R.c a0 = 0 := by simp [hR]
        have hR1 : R.c a1 = 3 := by simp [hR, h01.symm]
        have hR2 : R.c a2 = 3 := by simp [hR, h02.symm]
        refine repl_contra S hmin a0 a1 a2 h01 h02 h12 t u R htu (by omega) hqr ?_ (by omega) (by omega) 3 (by norm_num) ?_
        · refine ⟨?_, Or.inl rfl⟩
          unfold Row.sum
          rw [sum3' (fun l => (R.c l : ℝ) * v l) a0 a1 a2 h01 h02 h12, hR0, hR1, hR2]
          have : (u.c a1 : ℝ) = 6 := by exact_mod_cast hq
          have hb' : (u.b : ℝ) = 2 := by exact_mod_cast hb2
          rw [this, hb'] at hYZ
          show ((0 : ℕ) : ℝ) * v a0 + ((3 : ℕ) : ℝ) * v a1 + ((3 : ℕ) : ℝ) * v a2 = ((1 : ℕ) : ℝ)
          push_cast; linarith
        · intro l
          rcases cases3' a0 a1 a2 l h01 h02 h12 with e | e | e <;> rw [e]
          · omega
          · omega
          · omega
    · rcases arith_lt2 (u.c a1) (t.c a0) u.b t.b huq htp hbu hbt hgt (by linarith) with ⟨hq, hb, hp, hb2⟩ | ⟨hq, hb, hp, hb2⟩
      · set R : Row := ⟨fun l => if l = a0 then 2 else 0, 1⟩ with hR
        have hR0 : R.c a0 = 2 := by simp [hR]
        have hR1 : R.c a1 = 0 := by simp [hR, h01.symm]
        have hR2 : R.c a2 = 0 := by simp [hR, h02.symm]
        refine repl_contra S hmin a0 a1 a2 h01 h02 h12 t u R htu (by omega) hqr ?_ (by omega) (by omega) 2 (by norm_num) ?_
        · refine ⟨?_, Or.inl rfl⟩
          unfold Row.sum
          rw [sum3' (fun l => (R.c l : ℝ) * v l) a0 a1 a2 h01 h02 h12, hR0, hR1, hR2]
          have : (t.c a0 : ℝ) = 4 := by exact_mod_cast hp
          have hb' : (t.b : ℝ) = 2 := by exact_mod_cast hb2
          rw [this, hb'] at hXr
          show ((2 : ℕ) : ℝ) * v a0 + ((0 : ℕ) : ℝ) * v a1 + ((0 : ℕ) : ℝ) * v a2 = ((1 : ℕ) : ℝ)
          push_cast; linarith
        · intro l
          rcases cases3' a0 a1 a2 l h01 h02 h12 with e | e | e <;> rw [e]
          · omega
          · omega
          · omega
      · set R : Row := ⟨fun l => if l = a0 then 3 else 0, 1⟩ with hR
        have hR0 : R.c a0 = 3 := by simp [hR]
        have hR1 : R.c a1 = 0 := by simp [hR, h01.symm]
        have hR2 : R.c a2 = 0 := by simp [hR, h02.symm]
        refine repl_contra S hmin a0 a1 a2 h01 h02 h12 t u R htu (by omega) hqr ?_ (by omega) (by omega) 3 (by norm_num) ?_
        · refine ⟨?_, Or.inl rfl⟩
          unfold Row.sum
          rw [sum3' (fun l => (R.c l : ℝ) * v l) a0 a1 a2 h01 h02 h12, hR0, hR1, hR2]
          have : (t.c a0 : ℝ) = 6 := by exact_mod_cast hp
          have hb' : (t.b : ℝ) = 2 := by exact_mod_cast hb2
          rw [this, hb'] at hXr
          show ((3 : ℕ) : ℝ) * v a0 + ((0 : ℕ) : ℝ) * v a1 + ((0 : ℕ) : ℝ) * v a2 = ((1 : ℕ) : ℝ)
          push_cast; linarith
        · intro l
          rcases cases3' a0 a1 a2 l h01 h02 h12 with e | e | e <;> rw [e]
          · omega
          · omega
          · omega

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.lemma12_A
