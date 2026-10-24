-- Draft/LaczFormal4d.lean -- Laczkovich (Discrete Math 140 (1995)) Thm 4.1, the ARITHMETIC THEOREM `arith41` (no geometry; `LaczFormal4e` feeds it the tile identity of a similar dissection):
--   Data: tile angles m : Fin 3 -> R, positive, summing to pi, NOT all rational multiples of pi; target angles A_i = sum_l c i l m_l (c i l natural, the numbers of angles of type l at the i-th corner of T),
--         A_i > 0, sum A_i = pi; and the vertex consequence of "exactly N angles of each type": if P_l' < P_l (P_l = sum_i c i l) there is a vertex equation sum_k x_k m_k = v pi (v = 1, 2) with x_l < x_l'.
--   Conclusion: for a suitable permutation sigma of the tile angles (alpha,beta,gamma) = (m (sigma 0), m (sigma 1), m (sigma 2)) one of the printed cases (i)-(vi) holds for the target angles `Out`.
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 4.1), Beeson, Beeson-Zhang.
import Erdos634.Draft.LaczFormal4b
import Erdos634.Draft.LaczFormal4c

namespace Erdos634.Draft.LaczFormal4

set_option maxHeartbeats 1600000

theorem exists_perm3 : ∀ a b l : Fin 3, a ≠ b → a ≠ l → b ≠ l → ∃ σ : Equiv.Perm (Fin 3), σ 0 = a ∧ σ 1 = b ∧ σ 2 = l := by
  decide

theorem cases3 : ∀ a b l x : Fin 3, a ≠ b → a ≠ l → b ≠ l → x = a ∨ x = b ∨ x = l := by decide

theorem sum3 {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) : ∀ a b l : Fin 3, a ≠ b → a ≠ l → b ≠ l → ∑ i, f i = f a + f b + f l := by
  intro a b l h1 h2 h3
  fin_cases a <;> fin_cases b <;> fin_cases l <;> simp at h1 h2 h3 <;> simp [Fin.sum_univ_three] <;> abel

theorem exists_ab (P : Fin 3 → ℕ) : ∀ l : Fin 3, ∃ a b : Fin 3, a ≠ b ∧ a ≠ l ∧ b ≠ l ∧ P b ≤ P a := by
  intro l
  fin_cases l
  · rcases le_total (P 1) (P 2) with h | h
    · exact ⟨2, 1, by decide, by decide, by decide, h⟩
    · exact ⟨1, 2, by decide, by decide, by decide, h⟩
  · rcases le_total (P 0) (P 2) with h | h
    · exact ⟨2, 0, by decide, by decide, by decide, h⟩
    · exact ⟨0, 2, by decide, by decide, by decide, h⟩
  · rcases le_total (P 0) (P 1) with h | h
    · exact ⟨1, 0, by decide, by decide, by decide, h⟩
    · exact ⟨0, 1, by decide, by decide, by decide, h⟩

/-- The normalised case `r = 0`, `p >= q`. -/
theorem core (α β γ A0 A1 A2 : ℝ) (u0 v0 u1 v1 u2 v2 : ℕ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hs : α + β + γ = Real.pi)
    (hnot : ¬ ((∃ q : ℚ, α = q * Real.pi) ∧ (∃ q : ℚ, β = q * Real.pi) ∧ (∃ q : ℚ, γ = q * Real.pi)))
    (hA0 : A0 = (u0 : ℝ) * α + v0 * β) (hA1 : A1 = (u1 : ℝ) * α + v1 * β) (hA2 : A2 = (u2 : ℝ) * α + v2 * β)
    (hAs : A0 + A1 + A2 = Real.pi) (h0 : 0 < u0 + v0) (h1 : 0 < u1 + v1) (h2 : 0 < u2 + v2)
    (hqp : v0 + v1 + v2 ≤ u0 + u1 + u2)
    (hvc : 0 < u0 + u1 + u2 → ∃ x y z v : ℕ, (v = 1 ∨ v = 2) ∧ x < z ∧ (x : ℝ) * α + y * β + z * γ = v * Real.pi) :
    Out α β γ A0 A1 A2 ∨ Out β α γ A0 A1 A2 := by
  have hpq : ((u0 + u1 + u2 : ℕ) : ℝ) * α + ((v0 + v1 + v2 : ℕ) : ℝ) * β = Real.pi := by
    rw [hA0, hA1, hA2] at hAs
    push_cast
    linarith
  by_cases hbig : 3 ≤ u0 + u1 + u2 ∧ ¬ (u0 + u1 + u2 = 3 ∧ v0 + v1 + v2 = 0)
  · obtain ⟨x, y, z, v, hv, hxz, hE⟩ := hvc (by omega)
    obtain ⟨hp3, hq1, hq3, -⟩ := vtx_analysis α β γ hα hβ hγ hs hnot (u0 + u1 + u2) (v0 + v1 + v2) hbig.1 hqp (by omega) hpq
      x y z v hv hxz hE
    have hq : v0 + v1 + v2 = 1 ∨ v0 + v1 + v2 = 2 ∨ v0 + v1 + v2 = 3 := by omega
    rcases hq with hq | hq | hq
    · have hpq' : (3 : ℝ) * α + 1 * β = Real.pi := by
        rw [hp3, hq] at hpq; norm_num at hpq; linarith
      exact Or.inl (case_3_1 α β γ A0 A1 A2 u0 v0 u1 v1 u2 v2 hs hpq' hA0 hA1 hA2 hp3 hq h0 h1 h2)
    · have hpq' : (3 : ℝ) * α + 2 * β = Real.pi := by
        rw [hp3, hq] at hpq; norm_num at hpq; linarith
      exact Or.inl (case_3_2 α β γ A0 A1 A2 u0 v0 u1 v1 u2 v2 hs hpq' hA0 hA1 hA2 hp3 hq h0 h1 h2)
    · have hpq' : (3 : ℝ) * α + 3 * β = Real.pi := by
        rw [hp3, hq] at hpq; norm_num at hpq; linarith
      exact case_3_3 α β γ A0 A1 A2 u0 v0 u1 v1 u2 v2 hs hpq' hA0 hA1 hA2 hp3 hq h0 h1 h2
  · have hc : (u0 + u1 + u2 = 3 ∧ v0 + v1 + v2 = 0) ∨ (u0 + u1 + u2 = 2 ∧ v0 + v1 + v2 = 1) ∨
        (u0 + u1 + u2 = 2 ∧ v0 + v1 + v2 = 2) := by omega
    rcases hc with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩
    · have hpq' : (3 : ℝ) * α + 0 * β = Real.pi := by
        rw [hp, hq] at hpq; norm_num at hpq; linarith
      exact Or.inl (case_3_0 α β γ A0 A1 A2 u0 v0 u1 v1 u2 v2 hs hpq' hA0 hA1 hA2 hp hq h0 h1 h2)
    · have hpq' : (2 : ℝ) * α + 1 * β = Real.pi := by
        rw [hp, hq] at hpq; norm_num at hpq; linarith
      exact Or.inl (case_2_1 α β γ A0 A1 A2 u0 v0 u1 v1 u2 v2 hs hpq' hA0 hA1 hA2 hp hq h0 h1 h2)
    · have hpq' : (2 : ℝ) * α + 2 * β = Real.pi := by
        rw [hp, hq] at hpq; norm_num at hpq; linarith
      exact case_2_2 α β γ A0 A1 A2 u0 v0 u1 v1 u2 v2 hs hpq' hA0 hA1 hA2 hp hq h0 h1 h2

/-- **Laczkovich, Thm 4.1, arithmetic form.** -/
theorem arith41 (m A : Fin 3 → ℝ) (c : Fin 3 → Fin 3 → ℕ)
    (hpos : ∀ l, 0 < m l) (hsum : m 0 + m 1 + m 2 = Real.pi)
    (hnot : ¬ ∀ l, ∃ q : ℚ, m l = q * Real.pi)
    (hA : ∀ i, A i = ∑ l, (c i l : ℝ) * m l) (hAp : ∀ i, 0 < A i) (hAs : A 0 + A 1 + A 2 = Real.pi)
    (hvc : ∀ l l' : Fin 3, ∑ i, c i l' < ∑ i, c i l →
      ∃ (x : Fin 3 → ℕ) (v : ℕ), (v = 1 ∨ v = 2) ∧ x l < x l' ∧ ∑ k, (x k : ℝ) * m k = v * Real.pi) :
    ∃ σ : Equiv.Perm (Fin 3), Out (m (σ 0)) (m (σ 1)) (m (σ 2)) (A 0) (A 1) (A 2) := by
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
  · -- all positive: P = (1,1,1)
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
    have := case_111 (m 0) (m 1) (m 2) (A 0) (A 1) (A 2) (c 0 0) (c 0 1) (c 0 2) (c 1 0) (c 1 1) (c 1 2) (c 2 0) (c 2 1) (c 2 2)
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
    have hPe : ∀ l, ∑ i, c i l = c 0 l + c 1 l + c 2 l := fun l => by simp [Fin.sum_univ_three]
    have hnot' : ¬ ((∃ q : ℚ, m a = q * Real.pi) ∧ (∃ q : ℚ, m b = q * Real.pi) ∧ (∃ q : ℚ, m ℓ = q * Real.pi)) := by
      rintro ⟨ha, hb, hl⟩
      apply hnot
      intro x
      rcases cases3 a b ℓ x hab hal hbl with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hl
    have hrow' : ∀ i, 0 < c i a + c i b := fun i => by
      have h := hrow i
      have e : ∑ l, c i l = c i a + c i b + c i ℓ := sum3 (fun l => c i l) a b ℓ hab hal hbl
      rw [Fin.sum_univ_three] at e
      have := hzero i
      omega
    have hqp : c 0 b + c 1 b + c 2 b ≤ c 0 a + c 1 a + c 2 a := by
      simpa [Fin.sum_univ_three] using hPab
    have hvc' : 0 < c 0 a + c 1 a + c 2 a → ∃ x y z v : ℕ, (v = 1 ∨ v = 2) ∧ x < z ∧
        (x : ℝ) * m a + y * m b + z * m ℓ = v * Real.pi := by
      intro hp
      have hlt : ∑ i, c i ℓ < ∑ i, c i a := by rw [hPℓ]; simpa [Fin.sum_univ_three] using hp
      obtain ⟨x, v, hv, hxl, hE⟩ := hvc a ℓ hlt
      refine ⟨x a, x b, x ℓ, v, hv, hxl, ?_⟩
      rw [← hE, sum3 (fun k => (x k : ℝ) * m k) a b ℓ hab hal hbl]
    have key := core (m a) (m b) (m ℓ) (A 0) (A 1) (A 2) (c 0 a) (c 0 b) (c 1 a) (c 1 b) (c 2 a) (c 2 b)
      (hpos a) (hpos b) (hpos ℓ) hsum' hnot' (hAe 0) (hAe 1) (hAe 2) hAs (hrow' 0) (hrow' 1) (hrow' 2) hqp hvc'
    rcases key with k | k
    · obtain ⟨σ, h0, h1, h2⟩ := exists_perm3 a b ℓ hab hal hbl
      exact ⟨σ, by rw [h0, h1, h2]; exact k⟩
    · obtain ⟨σ, h0, h1, h2⟩ := exists_perm3 b a ℓ hab.symm hbl hal
      exact ⟨σ, by rw [h0, h1, h2]; exact k⟩

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.core
#print axioms Erdos634.Draft.LaczFormal4.arith41
