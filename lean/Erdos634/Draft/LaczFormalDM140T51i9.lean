-- Draft/LaczFormalDM140T51i9.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.1, the front lemma with the REFINED output `OutF` (only cases (i), (ii), (iii)).
--   `thm51_frontF` is `thm51_front` (T51a) with the first branch concluding `OutF` = (i) tile, (ii) gamma = pi/2 & (alpha,alpha,2beta), (iii) alpha = pi/3 & T equilateral
--   instead of the full 4.1-shaped `Out` (the proofs of `case_3_0, case_2_1, case_2_2, case_111`, `core_small` only ever produce these three cases).
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 4.1/5.1), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140T51a
import Erdos634.Draft.LaczFormal4c

set_option maxHeartbeats 8000000

namespace Erdos634.Draft.LaczFormal4

def OutF (α β γ a0 a1 a2 : ℝ) : Prop :=
  T3 a0 a1 a2 α β γ ∨ (γ = Real.pi / 2 ∧ T3 a0 a1 a2 α α (2 * β)) ∨ (α = Real.pi / 3 ∧ T3 a0 a1 a2 α α α)

section ctorsF
variable {α β γ a0 a1 a2 : ℝ}
theorem fi (h : T3 a0 a1 a2 α β γ) : OutF α β γ a0 a1 a2 := Or.inl h
theorem fii (hg : γ = Real.pi / 2) (h : T3 a0 a1 a2 α α (2 * β)) : OutF α β γ a0 a1 a2 := Or.inr (Or.inl ⟨hg, h⟩)
theorem fiii (ha : α = Real.pi / 3) (h : T3 a0 a1 a2 α α α) : OutF α β γ a0 a1 a2 := Or.inr (Or.inr ⟨ha, h⟩)
end ctorsF

theorem outF_out {α β γ a0 a1 a2 : ℝ} (h : OutF α β γ a0 a1 a2) : Out α β γ a0 a1 a2 := by
  rcases h with h | ⟨e, h⟩ | ⟨e, h⟩
  · exact out_i h
  · exact out_ii e h
  · exact out_iii e h

theorem case_3_0F (α β γ A0 A1 A2 : ℝ) (u0 v0 u1 v1 u2 v2 : ℕ) (hs : α + β + γ = Real.pi)
    (hpq : (3 : ℝ) * α + 0 * β = Real.pi)
    (hA0 : A0 = (u0 : ℝ) * α + v0 * β) (hA1 : A1 = (u1 : ℝ) * α + v1 * β) (hA2 : A2 = (u2 : ℝ) * α + v2 * β)
    (hu : u0 + u1 + u2 = 3) (hv : v0 + v1 + v2 = 0) (h0 : 0 < u0 + v0) (h1 : 0 < u1 + v1) (h2 : 0 < u2 + v2) :
    OutF α β γ A0 A1 A2 := by
  have key := sols_3_0 u0 v0 u1 v1 u2 v2 hu hv h0 h1 h2
  rcases key with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · -- rows [(1, 0), (1, 0), (1, 0)]
    norm_num at hA0 hA1 hA2
    exact fiii (by linarith) (t3_0 ⟨by linarith, by linarith, by linarith⟩)


theorem case_2_1F (α β γ A0 A1 A2 : ℝ) (u0 v0 u1 v1 u2 v2 : ℕ) (hs : α + β + γ = Real.pi)
    (hpq : (2 : ℝ) * α + 1 * β = Real.pi)
    (hA0 : A0 = (u0 : ℝ) * α + v0 * β) (hA1 : A1 = (u1 : ℝ) * α + v1 * β) (hA2 : A2 = (u2 : ℝ) * α + v2 * β)
    (hu : u0 + u1 + u2 = 2) (hv : v0 + v1 + v2 = 1) (h0 : 0 < u0 + v0) (h1 : 0 < u1 + v1) (h2 : 0 < u2 + v2) :
    OutF α β γ A0 A1 A2 := by
  have key := sols_2_1 u0 v0 u1 v1 u2 v2 hu hv h0 h1 h2
  rcases key with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · -- rows [(0, 1), (1, 0), (1, 0)]
    norm_num at hA0 hA1 hA2
    exact fi (t3_2 ⟨by linarith, by linarith, by linarith⟩)
  · -- rows [(1, 0), (0, 1), (1, 0)]
    norm_num at hA0 hA1 hA2
    exact fi (t3_0 ⟨by linarith, by linarith, by linarith⟩)
  · -- rows [(1, 0), (1, 0), (0, 1)]
    norm_num at hA0 hA1 hA2
    exact fi (t3_1 ⟨by linarith, by linarith, by linarith⟩)


theorem case_2_2F (α β γ A0 A1 A2 : ℝ) (u0 v0 u1 v1 u2 v2 : ℕ) (hs : α + β + γ = Real.pi)
    (hpq : (2 : ℝ) * α + 2 * β = Real.pi)
    (hA0 : A0 = (u0 : ℝ) * α + v0 * β) (hA1 : A1 = (u1 : ℝ) * α + v1 * β) (hA2 : A2 = (u2 : ℝ) * α + v2 * β)
    (hu : u0 + u1 + u2 = 2) (hv : v0 + v1 + v2 = 2) (h0 : 0 < u0 + v0) (h1 : 0 < u1 + v1) (h2 : 0 < u2 + v2) :
    OutF α β γ A0 A1 A2 ∨ OutF β α γ A0 A1 A2 := by
  have key := sols_2_2 u0 v0 u1 v1 u2 v2 hu hv h0 h1 h2
  rcases key with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · -- rows [(0, 1), (0, 1), (2, 0)]
    norm_num at hA0 hA1 hA2
    exact Or.inr (fii (by linarith) (t3_0 ⟨by linarith, by linarith, by linarith⟩))
  · -- rows [(0, 1), (1, 0), (1, 1)]
    norm_num at hA0 hA1 hA2
    exact Or.inl (fi (t3_2 ⟨by linarith, by linarith, by linarith⟩))
  · -- rows [(0, 1), (1, 1), (1, 0)]
    norm_num at hA0 hA1 hA2
    exact Or.inl (fi (t3_3 ⟨by linarith, by linarith, by linarith⟩))
  · -- rows [(0, 2), (1, 0), (1, 0)]
    norm_num at hA0 hA1 hA2
    exact Or.inl (fii (by linarith) (t3_4 ⟨by linarith, by linarith, by linarith⟩))
  · -- rows [(0, 1), (2, 0), (0, 1)]
    norm_num at hA0 hA1 hA2
    exact Or.inr (fii (by linarith) (t3_1 ⟨by linarith, by linarith, by linarith⟩))
  · -- rows [(1, 0), (0, 1), (1, 1)]
    norm_num at hA0 hA1 hA2
    exact Or.inl (fi (t3_0 ⟨by linarith, by linarith, by linarith⟩))
  · -- rows [(1, 0), (0, 2), (1, 0)]
    norm_num at hA0 hA1 hA2
    exact Or.inl (fii (by linarith) (t3_1 ⟨by linarith, by linarith, by linarith⟩))
  · -- rows [(1, 1), (0, 1), (1, 0)]
    norm_num at hA0 hA1 hA2
    exact Or.inl (fi (t3_5 ⟨by linarith, by linarith, by linarith⟩))
  · -- rows [(1, 0), (1, 0), (0, 2)]
    norm_num at hA0 hA1 hA2
    exact Or.inl (fii (by linarith) (t3_0 ⟨by linarith, by linarith, by linarith⟩))
  · -- rows [(1, 0), (1, 1), (0, 1)]
    norm_num at hA0 hA1 hA2
    exact Or.inl (fi (t3_1 ⟨by linarith, by linarith, by linarith⟩))
  · -- rows [(1, 1), (1, 0), (0, 1)]
    norm_num at hA0 hA1 hA2
    exact Or.inl (fi (t3_4 ⟨by linarith, by linarith, by linarith⟩))
  · -- rows [(2, 0), (0, 1), (0, 1)]
    norm_num at hA0 hA1 hA2
    exact Or.inr (fii (by linarith) (t3_4 ⟨by linarith, by linarith, by linarith⟩))


theorem case_111F (α β γ A0 A1 A2 : ℝ) (c00 c01 c02 c10 c11 c12 c20 c21 c22 : ℕ)
    (hA0 : A0 = (c00 : ℝ) * α + c01 * β + c02 * γ)
    (hA1 : A1 = (c10 : ℝ) * α + c11 * β + c12 * γ)
    (hA2 : A2 = (c20 : ℝ) * α + c21 * β + c22 * γ)
    (hc0 : c00 + c10 + c20 = 1) (hc1 : c01 + c11 + c21 = 1) (hc2 : c02 + c12 + c22 = 1)
    (h0 : 0 < c00 + c01 + c02) (h1 : 0 < c10 + c11 + c12) (h2 : 0 < c20 + c21 + c22) : OutF α β γ A0 A1 A2 := by
  have key := sols_111 c00 c01 c02 c10 c11 c12 c20 c21 c22 hc0 hc1 hc2 h0 h1 h2
  rcases key with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · norm_num at hA0 hA1 hA2
    exact fi (t3_0 ⟨by linarith, by linarith, by linarith⟩)
  · norm_num at hA0 hA1 hA2
    exact fi (t3_1 ⟨by linarith, by linarith, by linarith⟩)
  · norm_num at hA0 hA1 hA2
    exact fi (t3_2 ⟨by linarith, by linarith, by linarith⟩)
  · norm_num at hA0 hA1 hA2
    exact fi (t3_3 ⟨by linarith, by linarith, by linarith⟩)
  · norm_num at hA0 hA1 hA2
    exact fi (t3_4 ⟨by linarith, by linarith, by linarith⟩)
  · norm_num at hA0 hA1 hA2
    exact fi (t3_5 ⟨by linarith, by linarith, by linarith⟩)

theorem core_smallF (α β γ A0 A1 A2 : ℝ) (u0 v0 u1 v1 u2 v2 : ℕ)
    (hs : α + β + γ = Real.pi)
    (hA0 : A0 = (u0 : ℝ) * α + v0 * β) (hA1 : A1 = (u1 : ℝ) * α + v1 * β) (hA2 : A2 = (u2 : ℝ) * α + v2 * β)
    (hAs : A0 + A1 + A2 = Real.pi) (h0 : 0 < u0 + v0) (h1 : 0 < u1 + v1) (h2 : 0 < u2 + v2)
    (hqp : v0 + v1 + v2 ≤ u0 + u1 + u2)
    (hsmall : ¬ (3 ≤ u0 + u1 + u2 ∧ ¬ (u0 + u1 + u2 = 3 ∧ v0 + v1 + v2 = 0))) :
    OutF α β γ A0 A1 A2 ∨ OutF β α γ A0 A1 A2 := by
  have hpq : ((u0 + u1 + u2 : ℕ) : ℝ) * α + ((v0 + v1 + v2 : ℕ) : ℝ) * β = Real.pi := by
    rw [hA0, hA1, hA2] at hAs
    push_cast
    linarith
  have hc : (u0 + u1 + u2 = 3 ∧ v0 + v1 + v2 = 0) ∨ (u0 + u1 + u2 = 2 ∧ v0 + v1 + v2 = 1) ∨
      (u0 + u1 + u2 = 2 ∧ v0 + v1 + v2 = 2) := by omega
  rcases hc with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩
  · have hpq' : (3 : ℝ) * α + 0 * β = Real.pi := by
      rw [hp, hq] at hpq; norm_num at hpq; linarith
    exact Or.inl (case_3_0F α β γ A0 A1 A2 u0 v0 u1 v1 u2 v2 hs hpq' hA0 hA1 hA2 hp hq h0 h1 h2)
  · have hpq' : (2 : ℝ) * α + 1 * β = Real.pi := by
      rw [hp, hq] at hpq; norm_num at hpq; linarith
    exact Or.inl (case_2_1F α β γ A0 A1 A2 u0 v0 u1 v1 u2 v2 hs hpq' hA0 hA1 hA2 hp hq h0 h1 h2)
  · have hpq' : (2 : ℝ) * α + 2 * β = Real.pi := by
      rw [hp, hq] at hpq; norm_num at hpq; linarith
    exact case_2_2F α β γ A0 A1 A2 u0 v0 u1 v1 u2 v2 hs hpq' hA0 hA1 hA2 hp hq h0 h1 h2

/-- **Laczkovich, Thm 5.1 front lemma (rational angles allowed).** -/
theorem thm51_frontF (m A : Fin 3 → ℝ) (c : Fin 3 → Fin 3 → ℕ)
    (hpos : ∀ l, 0 < m l) (hsum : m 0 + m 1 + m 2 = Real.pi)
    (hA : ∀ i, A i = ∑ l, (c i l : ℝ) * m l) (hAp : ∀ i, 0 < A i) (hAs : A 0 + A 1 + A 2 = Real.pi)
    (hvc : ∀ l l' : Fin 3, ∑ i, c i l' < ∑ i, c i l →
      ∃ (x : Fin 3 → ℕ) (v : ℕ), (v = 1 ∨ v = 2) ∧ x l < x l' ∧ ∑ k, (x k : ℝ) * m k = v * Real.pi) :
    (∃ σ : Equiv.Perm (Fin 3), OutF (m (σ 0)) (m (σ 1)) (m (σ 2)) (A 0) (A 1) (A 2)) ∨
    (∃ a b ℓ : Fin 3, a ≠ b ∧ a ≠ ℓ ∧ b ≠ ℓ ∧ (∀ i, c i ℓ = 0) ∧ (∀ i, 0 < c i a + c i b) ∧
      ∑ i, c i b ≤ ∑ i, c i a ∧ 3 ≤ ∑ i, c i a ∧ ¬ (∑ i, c i a = 3 ∧ ∑ i, c i b = 0) ∧
      ((∑ i, c i a : ℕ) : ℝ) * m a + ((∑ i, c i b : ℕ) : ℝ) * m b = Real.pi ∧
      ∃ x y z v : ℕ, (v = 1 ∨ v = 2) ∧ x < z ∧ (x : ℝ) * m a + y * m b + z * m ℓ = v * Real.pi) := by
  have hpi := Real.pi_pos
  have hrow : ∀ i, 0 < c i 0 + c i 1 + c i 2 := by
    intro i
    by_contra hh
    have h0 : c i 0 = 0 := by omega
    have h1 : c i 1 = 0 := by omega
    have h2 : c i 2 = 0 := by omega
    have := hA i
    simp [Fin.sum_univ_three, h0, h1, h2] at this
    linarith [hAp i]
  have hPsum : ∑ l, ((∑ i, c i l : ℕ) : ℝ) * m l = Real.pi := by
    have : ∑ l, ((∑ i, c i l : ℕ) : ℝ) * m l = ∑ i, A i := by
      simp_rw [hA, Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_comm
    rw [this, Fin.sum_univ_three]; exact hAs
  by_cases hall : ∀ l, 0 < ∑ i, c i l
  · left
    have hP1 : ∀ l, ∑ i, c i l = 1 := by
      have key : ∀ l, ((∑ i, c i l : ℕ) : ℝ) - 1 = 0 := by
        have hnn : ∀ l, 0 ≤ (((∑ i, c i l : ℕ) : ℝ) - 1) * m l := fun l => by
          have : (1 : ℝ) ≤ ((∑ i, c i l : ℕ) : ℝ) := by exact_mod_cast hall l
          exact mul_nonneg (by linarith) (hpos l).le
        have hz : ∑ l, (((∑ i, c i l : ℕ) : ℝ) - 1) * m l = 0 := by
          simp only [sub_mul, Finset.sum_sub_distrib, one_mul]
          rw [hPsum, Fin.sum_univ_three]; linarith
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hnn l)).1 hz
        intro l
        have := h0 l (Finset.mem_univ _)
        rcases mul_eq_zero.1 this with h | h
        · exact h
        · exact absurd h (hpos l).ne'
      intro l
      have := key l
      have : ((∑ i, c i l : ℕ) : ℝ) = 1 := by linarith
      exact_mod_cast this
    refine ⟨1, ?_⟩
    have e : ∀ i, A i = (c i 0 : ℝ) * m 0 + c i 1 * m 1 + c i 2 * m 2 := fun i => by rw [hA i, Fin.sum_univ_three]
    have c0 : c 0 0 + c 1 0 + c 2 0 = 1 := by have := hP1 0; simpa [Fin.sum_univ_three] using this
    have c1 : c 0 1 + c 1 1 + c 2 1 = 1 := by have := hP1 1; simpa [Fin.sum_univ_three] using this
    have c2 : c 0 2 + c 1 2 + c 2 2 = 1 := by have := hP1 2; simpa [Fin.sum_univ_three] using this
    have := case_111F (m 0) (m 1) (m 2) (A 0) (A 1) (A 2) (c 0 0) (c 0 1) (c 0 2) (c 1 0) (c 1 1) (c 1 2) (c 2 0) (c 2 1) (c 2 2)
      (e 0) (e 1) (e 2) c0 c1 c2 (hrow 0) (hrow 1) (hrow 2)
    simpa using this
  · push Not at hall
    obtain ⟨ℓ, hℓ⟩ := hall
    have hPℓ : ∑ i, c i ℓ = 0 := by omega
    obtain ⟨a, b, hab, hal, hbl, hPab⟩ := exists_ab (fun l => ∑ i, c i l) ℓ
    have hzero : ∀ i, c i ℓ = 0 := fun i => (Finset.sum_eq_zero_iff.1 hPℓ) i (Finset.mem_univ _)
    have hsum' : m a + m b + m ℓ = Real.pi := by rw [← sum3 m a b ℓ hab hal hbl, Fin.sum_univ_three]; exact hsum
    have hAe : ∀ i, A i = (c i a : ℝ) * m a + c i b * m b := by
      intro i
      rw [hA i, sum3 (fun l => (c i l : ℝ) * m l) a b ℓ hab hal hbl]
      simp [hzero i]
    have hrow' : ∀ i, 0 < c i a + c i b := fun i => by
      have h := hrow i
      have e : ∑ l, c i l = c i a + c i b + c i ℓ := sum3 (fun l => c i l) a b ℓ hab hal hbl
      rw [Fin.sum_univ_three] at e
      have := hzero i
      omega
    have hqp : c 0 b + c 1 b + c 2 b ≤ c 0 a + c 1 a + c 2 a := by
      simpa [Fin.sum_univ_three] using hPab
    have hAs' : (c 0 a : ℝ) * m a + c 0 b * m b + ((c 1 a : ℝ) * m a + c 1 b * m b) + ((c 2 a : ℝ) * m a + c 2 b * m b) = Real.pi := by
      rw [← hAe 0, ← hAe 1, ← hAe 2]; exact hAs
    by_cases hbig : 3 ≤ c 0 a + c 1 a + c 2 a ∧ ¬ (c 0 a + c 1 a + c 2 a = 3 ∧ c 0 b + c 1 b + c 2 b = 0)
    · right
      refine ⟨a, b, ℓ, hab, hal, hbl, hzero, hrow', hPab, ?_, ?_, ?_, ?_⟩
      · simpa [Fin.sum_univ_three] using hbig.1
      · simpa [Fin.sum_univ_three] using hbig.2
      · have : ((∑ i, c i a : ℕ) : ℝ) * m a + ((∑ i, c i b : ℕ) : ℝ) * m b =
            ((c 0 a : ℝ) * m a + c 0 b * m b) + ((c 1 a : ℝ) * m a + c 1 b * m b) + ((c 2 a : ℝ) * m a + c 2 b * m b) := by
          simp only [Fin.sum_univ_three]; push_cast; ring
        rw [this]; linarith
      · have hlt : ∑ i, c i ℓ < ∑ i, c i a := by rw [hPℓ]; simpa [Fin.sum_univ_three] using (by omega : 0 < c 0 a + c 1 a + c 2 a)
        obtain ⟨x, v, hv, hxl, hE⟩ := hvc a ℓ hlt
        refine ⟨x a, x b, x ℓ, v, hv, hxl, ?_⟩
        rw [← hE, sum3 (fun k => (x k : ℝ) * m k) a b ℓ hab hal hbl]
    · left
      have key := core_smallF (m a) (m b) (m ℓ) (A 0) (A 1) (A 2) (c 0 a) (c 0 b) (c 1 a) (c 1 b) (c 2 a) (c 2 b)
        hsum' (hAe 0) (hAe 1) (hAe 2) hAs (hrow' 0) (hrow' 1) (hrow' 2) hqp hbig
      rcases key with k | k
      · obtain ⟨σ, h0, h1, h2⟩ := exists_perm3 a b ℓ hab hal hbl
        exact ⟨σ, by rw [h0, h1, h2]; exact k⟩
      · obtain ⟨σ, h0, h1, h2⟩ := exists_perm3 b a ℓ hab.symm hbl hal
        exact ⟨σ, by rw [h0, h1, h2]; exact k⟩

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.thm51_frontF
