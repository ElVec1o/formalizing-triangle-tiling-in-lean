-- Draft/LaczFormalDM140T51n.lean -- Laczkovich (Discrete Math. 140 (1995)) THEOREM 5.1, clause (iii) EXACT.
--   `Out51x` = `Out51` (T51d) with clause (iii) replaced by the printed list: T equilateral AND the tile is one of the triples
--   (pi/6,pi/6,2pi/3), (pi/3,pi/6,pi/2), (pi/3,pi/12,7pi/12), (pi/3,pi/30,19pi/30), (pi/3,7pi/30,13pi/30), (pi/3,pi/3,pi/3)
--   (the tile angles up to the permutation `sigma` of the statement).  The old bare disjunct `alpha = pi/3` (beta, gamma free) is gone.
--   `thm51_similar_exact`: same hypotheses as `thm51_similar` (T51i10), conclusion `Out51x`.
--   Route: `thm51_frontG` (T51n0) moves the corner count (3,0) to the role branch; `case30` applies the conjugate data `ConjTile` (p,q)=(3,0) to get
--   `T51m.admP n b` (cj numerators for k = 1, 2 mod 3), then `T51m.thm51_case_iii_exact` (T51m2) gives b/n in {1/30,1/12,1/6,7/30,1/3,13/30,1/2,7/12,19/30}.
--   Everything else is a verbatim copy of the T51i8/T51i10 chain with `Out51x`.
-- NOTE, UNAUDITED.  Standard axioms, no sorry.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.1, Lemma 5.2), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140T51n0
import Erdos634.Draft.LaczFormalDM140T51m2
import Erdos634.Draft.LaczFormalDM140T51i10
import Erdos634.Draft.LaczFormalDM140T51i15

open scoped Classical
open Erdos634.Draft.LaczFormal.T51i4 (Case7)

set_option maxHeartbeats 8000000

namespace Erdos634.Draft.LaczFormal4
namespace T51d
open T51dP

/-- The printed triples of clause (iii) (T equilateral), as ordered tile angles. -/
def Tri6 (α β γ : ℝ) : Prop :=
  (α = Real.pi / 6 ∧ β = Real.pi / 6 ∧ γ = 2 * Real.pi / 3) ∨ (α = Real.pi / 3 ∧ β = Real.pi / 6 ∧ γ = Real.pi / 2) ∨
  (α = Real.pi / 3 ∧ β = Real.pi / 12 ∧ γ = 7 * Real.pi / 12) ∨ (α = Real.pi / 3 ∧ β = Real.pi / 30 ∧ γ = 19 * Real.pi / 30) ∨
  (α = Real.pi / 3 ∧ β = 7 * Real.pi / 30 ∧ γ = 13 * Real.pi / 30) ∨ (α = Real.pi / 3 ∧ β = Real.pi / 3 ∧ γ = Real.pi / 3)

/-- **Theorem 5.1 (DM 140), the printed output with clause (iii) exact.** -/
def Out51x (α β γ a0 a1 a2 : ℝ) : Prop :=
  T3 a0 a1 a2 α β γ ∨ (γ = Real.pi / 2 ∧ T3 a0 a1 a2 α α (2 * β)) ∨
  (T3 a0 a1 a2 (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) ∧ Tri6 α β γ) ∨
  (α = Real.pi / 6 ∧ β = Real.pi / 6 ∧ γ = 2 * Real.pi / 3 ∧ T3 a0 a1 a2 (Real.pi / 6) (Real.pi / 3) (Real.pi / 2)) ∨
  (α = Real.pi / 10 ∧ β = 3 * Real.pi / 10 ∧ γ = 6 * Real.pi / 10 ∧ T3 a0 a1 a2 (3 * Real.pi / 10) (3 * Real.pi / 10) (4 * Real.pi / 10)) ∨
  (α = Real.pi / 10 ∧ β = 2 * Real.pi / 10 ∧ γ = 7 * Real.pi / 10 ∧ T3 a0 a1 a2 (Real.pi / 10) (Real.pi / 10) (8 * Real.pi / 10)) ∨
  (Case7 α β γ ∧ T3 a0 a1 a2 (Real.pi / 4) (Real.pi / 4) (Real.pi / 2))

theorem out51x_of_outG {α β γ a0 a1 a2 : ℝ} (h : OutG α β γ a0 a1 a2) : Out51x α β γ a0 a1 a2 := by
  rcases h with h | ⟨e, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨e, h⟩)

theorem exact_triple {α β γ : ℝ} (hα : α = Real.pi / 3) (hs : α + β + γ = Real.pi)
    (hb : β = Real.pi / 30 ∨ β = Real.pi / 12 ∨ β = Real.pi / 6 ∨ β = 7 * Real.pi / 30 ∨ β = Real.pi / 3 ∨ β = 13 * Real.pi / 30 ∨
      β = Real.pi / 2 ∨ β = 7 * Real.pi / 12 ∨ β = 19 * Real.pi / 30) : Tri6 α β γ ∨ Tri6 α γ β := by
  rcases hb with h | h | h | h | h | h | h | h | h
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hα, h, by linarith⟩))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hα, h, by linarith⟩)))
  · exact Or.inl (Or.inr (Or.inl ⟨hα, h, by linarith⟩))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hα, h, by linarith⟩)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hα, h, by linarith⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hα, by linarith, h⟩)))))
  · exact Or.inr (Or.inr (Or.inl ⟨hα, by linarith, h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hα, by linarith, h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hα, by linarith, h⟩))))

theorem mb_val {n x j k : ℕ} (hn : 0 < n) (hk : 0 < k) (h : x * k = j * n) {m : ℝ} (hm : m = x * Real.pi / n) :
    m = j * Real.pi / k := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have h' : (x : ℝ) * k = j * n := by exact_mod_cast h
  rw [hm, div_eq_div_iff hnR.ne' hkR.ne']
  linear_combination Real.pi * h'

theorem out51x_of_nprint {n a b c : ℤ} (hn : 0 < n) (t : Fin 3 → ℤ) (α β γ a0 a1 a2 : ℝ)
    (hα : α = a * (Real.pi / n)) (hβ : β = b * (Real.pi / n)) (hγ : γ = c * (Real.pi / n))
    (h0 : a0 = t 0 * (Real.pi / n)) (h1 : a1 = t 1 * (Real.pi / n)) (h2 : a2 = t 2 * (Real.pi / n))
    (h : NPrint n a b c t) : Out51x α β γ a0 a1 a2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set ρ : ℝ := Real.pi / n with hρ
  have hπ : Real.pi = (n : ℝ) * ρ := by rw [hρ]; field_simp
  have T := fun (x y z : ℤ) (X Y Z : ℝ) (hX : X = x * ρ) (hY : Y = y * ρ) (hZ : Z = z * ρ) (hh : T3z t x y z) =>
    t3_cast ρ t x y z a0 a1 a2 X Y Z h0 h1 h2 hX hY hZ hh
  -- value of `x * ρ` when `k x = j n`
  have R : ∀ (x : ℤ) (k j : ℕ), 0 < k → (k : ℤ) * x = (j : ℤ) * n → (x : ℝ) * ρ = (j : ℝ) * Real.pi / k :=
    fun x k j hk hh => ratio hn hk hh
  have Rv : ∀ (x : ℤ) (k j : ℕ), 0 < k → (k : ℤ) * x = (j : ℤ) * n → ∀ V : ℝ, V = (j : ℝ) * Real.pi / k → V = x * ρ :=
    fun x k j hk hh V hV => by rw [hV, R x k j hk hh]
  rcases h with h | ⟨e, h⟩ | ⟨hq, hh0, hh1, hh2⟩ | ⟨e1, e2, e3, h⟩ | ⟨e1, e2, e3, h⟩ | ⟨e1, e2, e3, h⟩
  · exact Or.inl (T _ _ _ _ _ _ hα hβ hγ h)
  · refine Or.inr (Or.inl ⟨?_, T _ _ _ _ _ _ hα hα (by rw [hβ]; push_cast; ring) h⟩)
    rw [hγ, R c 2 1 (by norm_num) (by push_cast; linarith)]; push_cast; ring
  · -- (iii)
    have eq3 : T3 a0 a1 a2 (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) :=
      Or.inl ⟨by rw [h0, R (t 0) 3 1 (by norm_num) (by push_cast; linarith)]; push_cast; ring,
        by rw [h1, R (t 1) 3 1 (by norm_num) (by push_cast; linarith)]; push_cast; ring,
        by rw [h2, R (t 2) 3 1 (by norm_num) (by push_cast; linarith)]; push_cast; ring⟩
    refine Or.inr (Or.inr (Or.inl ⟨eq3, ?_⟩))
    rcases hq with ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩
    · refine Or.inl ⟨?_, ?_, ?_⟩
      · rw [hα, R a 6 1 (by norm_num) (by push_cast; linarith)]; push_cast; ring
      · rw [hβ, R b 6 1 (by norm_num) (by push_cast; linarith)]; push_cast; ring
      · rw [hγ, R c 3 2 (by norm_num) (by push_cast; linarith)]; push_cast; ring
    · refine Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩))
      · rw [hα, R a 3 1 (by norm_num) (by push_cast; linarith)]; push_cast; ring
      · rw [hβ, R b 12 1 (by norm_num) (by push_cast; linarith)]; push_cast; ring
      · rw [hγ, R c 12 7 (by norm_num) (by push_cast; linarith)]; push_cast; ring
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩)))
      · rw [hα, R a 3 1 (by norm_num) (by push_cast; linarith)]; push_cast; ring
      · rw [hβ, R b 30 1 (by norm_num) (by push_cast; linarith)]; push_cast; ring
      · rw [hγ, R c 30 19 (by norm_num) (by push_cast; linarith)]; push_cast; ring
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩))))
      · rw [hα, R a 3 1 (by norm_num) (by push_cast; linarith)]; push_cast; ring
      · rw [hβ, R b 30 7 (by norm_num) (by push_cast; linarith)]; push_cast; ring
      · rw [hγ, R c 30 13 (by norm_num) (by push_cast; linarith)]; push_cast; ring
  · -- (iv)
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_⟩)))
    · rw [hα, R a 6 1 (by norm_num) (by push_cast; linarith)]; push_cast; ring
    · rw [hβ, R b 6 1 (by norm_num) (by push_cast; linarith)]; push_cast; ring
    · rw [hγ, R c 3 2 (by norm_num) (by push_cast; linarith)]; push_cast; ring
    · exact T _ _ _ _ _ _ (Rv a 6 1 (by norm_num) (by push_cast; linarith) _ (by push_cast; ring))
        (Rv (2 * a) 3 1 (by norm_num) (by push_cast; linarith) _ (by push_cast; ring))
        (Rv (3 * a) 2 1 (by norm_num) (by push_cast; linarith) _ (by push_cast; ring)) h
  · -- (v)
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_⟩))))
    · rw [hα, R a 10 1 (by norm_num) (by push_cast; linarith)]; push_cast; ring
    · rw [hβ, R b 10 3 (by norm_num) (by push_cast; linarith)]; push_cast; ring
    · rw [hγ, R c 10 6 (by norm_num) (by push_cast; linarith)]; push_cast; ring
    · exact T _ _ _ _ _ _ (Rv (3 * a) 10 3 (by norm_num) (by push_cast; linarith) _ (by push_cast; ring))
        (Rv (3 * a) 10 3 (by norm_num) (by push_cast; linarith) _ (by push_cast; ring))
        (Rv (4 * a) 10 4 (by norm_num) (by push_cast; linarith) _ (by push_cast; ring)) h
  · -- (vi)
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_⟩)))))
    · rw [hα, R a 10 1 (by norm_num) (by push_cast; linarith)]; push_cast; ring
    · rw [hβ, R b 10 2 (by norm_num) (by push_cast; linarith)]; push_cast; ring
    · rw [hγ, R c 10 7 (by norm_num) (by push_cast; linarith)]; push_cast; ring
    · exact T _ _ _ _ _ _ (Rv a 10 1 (by norm_num) (by push_cast; linarith) _ (by push_cast; ring))
        (Rv a 10 1 (by norm_num) (by push_cast; linarith) _ (by push_cast; ring))
        (Rv (8 * a) 10 8 (by norm_num) (by push_cast; linarith) _ (by push_cast; ring)) h

theorem outPx_realP {n : ℕ} (hn : 0 < n) (m A : Fin 3 → ℝ) (na : Fin 3 → ℕ)
    (hna : ∀ l, m l = na l * Real.pi / n) (a b ℓ : Fin 3) (hab : a ≠ b) (hal : a ≠ ℓ) (hbl : b ≠ ℓ)
    (t : Fin 3 → ℤ) (hA : ∀ i, A i = (t i : ℝ) * (Real.pi / (n : ℝ)))
    (h : NPrintP (n : ℤ) (na a) (na b) (na ℓ) t) :
    ∃ σ : Equiv.Perm (Fin 3), Out51x (m (σ 0)) (m (σ 1)) (m (σ 2)) (A 0) (A 1) (A 2) := by
  have hm : ∀ l, m l = (((na l : ℕ) : ℤ) : ℝ) * (Real.pi / (((n : ℤ)) : ℝ)) := fun l => by
    rw [hna l]; push_cast; ring
  have hA' : ∀ i, A i = (t i : ℝ) * (Real.pi / (((n : ℤ)) : ℝ)) := fun i => by rw [hA i]; simp
  have hn' : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have key : ∀ (x y z : Fin 3) (σ : Equiv.Perm (Fin 3)), σ 0 = x → σ 1 = y → σ 2 = z →
      NPrint (n : ℤ) (na x) (na y) (na z) t →
      ∃ σ : Equiv.Perm (Fin 3), Out51x (m (σ 0)) (m (σ 1)) (m (σ 2)) (A 0) (A 1) (A 2) :=
    fun x y z σ e0 e1 e2 hh => ⟨σ, by
      rw [e0, e1, e2]
      exact out51x_of_nprint hn' t _ _ _ _ _ _ (hm x) (hm y) (hm z) (hA' 0) (hA' 1) (hA' 2) hh⟩
  rcases h with h | h | h | h | h | h
  · obtain ⟨σ, e0, e1, e2⟩ := exists_perm3 a b ℓ hab hal hbl; exact key a b ℓ σ e0 e1 e2 h
  · obtain ⟨σ, e0, e1, e2⟩ := exists_perm3 a ℓ b hal hab hbl.symm; exact key a ℓ b σ e0 e1 e2 h
  · obtain ⟨σ, e0, e1, e2⟩ := exists_perm3 b a ℓ hab.symm hbl hal; exact key b a ℓ σ e0 e1 e2 h
  · obtain ⟨σ, e0, e1, e2⟩ := exists_perm3 b ℓ a hbl hab.symm hal.symm; exact key b ℓ a σ e0 e1 e2 h
  · obtain ⟨σ, e0, e1, e2⟩ := exists_perm3 ℓ a b hal.symm hbl.symm hab; exact key ℓ a b σ e0 e1 e2 h
  · obtain ⟨σ, e0, e1, e2⟩ := exists_perm3 ℓ b a hbl.symm hal.symm hab.symm; exact key ℓ b a σ e0 e1 e2 h

/-- The corner count `(p,q) = (3,0)` (tile angle pi/3, T equilateral): the conjugate data give `admP`, hence beta in the nine values. -/
theorem case30 {n : ℕ} (hn : 0 < n) (m A : Fin 3 → ℝ) (c : Fin 3 → Fin 3 → ℕ) (na : Fin 3 → ℕ)
    (hna : ∀ l, m l = na l * Real.pi / n) (a b ℓ : Fin 3) (hab : a ≠ b) (hal : a ≠ ℓ) (hbl : b ≠ ℓ)
    (hzero : ∀ i, c i ℓ = 0) (hrow : ∀ i, 0 < c i a + c i b)
    (hAe : ∀ i, A i = (c i a : ℝ) * m a + c i b * m b) (hs' : m a + m b + m ℓ = Real.pi)
    (hna_pos : ∀ l, 0 < na l) (hsum_nat : na a + na b + na ℓ = n)
    (hpq_nat : (∑ i, c i a) * na a + (∑ i, c i b) * na b = n)
    (h30 : ∑ i, c i a = 3 ∧ ∑ i, c i b = 0) {V : ℕ × ℕ × ℕ → Prop}
    (hconj : ConjTile n (na a) (na b) (na ℓ) (∑ i, c i a) (∑ i, c i b) V) :
    ∃ σ : Equiv.Perm (Fin 3), Out51x (m (σ 0)) (m (σ 1)) (m (σ 2)) (A 0) (A 1) (A 2) := by
  obtain ⟨h3, h0⟩ := h30
  rw [h3, h0] at hpq_nat
  rw [h3, h0] at hconj
  have hn3 : 3 * na a = n := by omega
  have hta := hna_pos a
  have hb0 := hna_pos b
  have hl0 := hna_pos ℓ
  have hlt : 3 * na b < 2 * n := by omega
  have hadm : T51m.admP n (na b) := by
    intro k hk hg
    have hcop : Nat.Coprime k (2 * n) := hg
    obtain ⟨η, hpa, hpb, hpl, hsm, hpq3, -⟩ := hconj k hcop
    have h3k : k % 3 ≠ 0 := by
      intro hd
      have h3d : 3 ∣ k := Nat.dvd_of_mod_eq_zero hd
      have : 3 ∣ Nat.gcd k (2 * n) := Nat.dvd_gcd h3d ⟨2 * na a, by omega⟩
      rw [hg] at this
      omega
    have hlt' := Nat.mod_lt (k * na b) hn
    have e1 : k % 3 = 1 → k * na a % n = na a := by
      intro hk1
      obtain ⟨q, hq⟩ : ∃ q, k = 3 * q + 1 := ⟨k / 3, by omega⟩
      have e : k * na a = na a + n * q := by
        rw [hq, ← hn3]; ring
      rw [e, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt (by omega)
    have e2 : k % 3 = 2 → k * na a % n = 2 * na a := by
      intro hk2
      obtain ⟨q, hq⟩ : ∃ q, k = 3 * q + 2 := ⟨k / 3, by omega⟩
      have e : k * na a = 2 * na a + n * q := by
        rw [hq, ← hn3]; ring
      rw [e, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt (by omega)
    have cjt : ∀ x, cj n k x true = k * x % n := fun x => by simp [cj]
    have cjf : ∀ x, cj n k x false = n - k * x % n := fun x => by simp [cj]
    constructor
    · intro hk1
      have := e1 hk1
      cases η
      · rw [cjf, cjf, cjf] at *; omega
      · rw [cjt, cjt, cjt] at *; omega
    · intro hk2
      have := e2 hk2
      cases η
      · rw [cjf, cjf, cjf] at *; omega
      · rw [cjt, cjt, cjt] at *; omega
  have hknown := T51m.thm51_case_iii_exact (n := n) (b := na b) ⟨na a, by omega⟩ hn hb0 hlt (T51m.adm_iff.2 hadm)
  have hk9 : na b * 30 = 1 * n ∨ na b * 12 = 1 * n ∨ na b * 6 = 1 * n ∨ na b * 30 = 7 * n ∨ na b * 3 = 1 * n ∨
      na b * 30 = 13 * n ∨ na b * 2 = 1 * n ∨ na b * 12 = 7 * n ∨ na b * 30 = 19 * n := by
    simp [T51k.known] at hknown
    omega
  have hα : m a = Real.pi / 3 := by
    rw [hna a]
    have : (n : ℝ) = 3 * na a := by exact_mod_cast hn3.symm
    have hp : (na a : ℝ) ≠ 0 := by exact_mod_cast hta.ne'
    rw [this]; field_simp
  have hcb : ∀ i, c i b = 0 := fun i => (Finset.sum_eq_zero_iff.1 h0) i (Finset.mem_univ _)
  have hca : ∀ i, c i a = 1 := by
    have hs3 : c 0 a + c 1 a + c 2 a = 3 := by simpa [Fin.sum_univ_three] using h3
    have r0 := hrow 0; have r1 := hrow 1; have r2 := hrow 2
    have z0 := hcb 0; have z1 := hcb 1; have z2 := hcb 2
    intro i; fin_cases i <;> simp <;> omega
  have hAi : ∀ i, A i = Real.pi / 3 := fun i => by rw [hAe i, hcb i, hca i, hα]; simp
  have eqT : T3 (A 0) (A 1) (A 2) (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) :=
    t3_0 ⟨hAi 0, hAi 1, hAi 2⟩
  have hbv : m b = Real.pi / 30 ∨ m b = Real.pi / 12 ∨ m b = Real.pi / 6 ∨ m b = 7 * Real.pi / 30 ∨ m b = Real.pi / 3 ∨
      m b = 13 * Real.pi / 30 ∨ m b = Real.pi / 2 ∨ m b = 7 * Real.pi / 12 ∨ m b = 19 * Real.pi / 30 := by
    have M := fun {j k : ℕ} (hk : 0 < k) (h : na b * k = j * n) => mb_val hn hk h (hna b)
    rcases hk9 with h | h | h | h | h | h | h | h | h
    · left; have := M (by norm_num) h; rw [this]; push_cast; ring
    · right; left; have := M (by norm_num) h; rw [this]; push_cast; ring
    · right; right; left; have := M (by norm_num) h; rw [this]; push_cast; ring
    · right; right; right; left; have := M (by norm_num) h; rw [this]; push_cast; ring
    · right; right; right; right; left; have := M (by norm_num) h; rw [this]; push_cast; ring
    · right; right; right; right; right; left; have := M (by norm_num) h; rw [this]; push_cast; ring
    · right; right; right; right; right; right; left; have := M (by norm_num) h; rw [this]; push_cast; ring
    · right; right; right; right; right; right; right; left; have := M (by norm_num) h; rw [this]; push_cast; ring
    · right; right; right; right; right; right; right; right; have := M (by norm_num) h; rw [this]; push_cast; ring
  rcases exact_triple hα hs' hbv with h | h
  · obtain ⟨σ, e0, e1, e2⟩ := exists_perm3 a b ℓ hab hal hbl
    exact ⟨σ, by rw [e0, e1, e2]; exact Or.inr (Or.inr (Or.inl ⟨eqT, h⟩))⟩
  · obtain ⟨σ, e0, e1, e2⟩ := exists_perm3 a ℓ b hal hab hbl.symm
    exact ⟨σ, by rw [e0, e1, e2]; exact Or.inr (Or.inr (Or.inl ⟨eqT, h⟩))⟩

theorem thm51_modulo_conjG
    (Rz : (Fin 3 → ℕ) → Prop)
    (m A : Fin 3 → ℝ) (c : Fin 3 → Fin 3 → ℕ)
    (hpos : ∀ l, 0 < m l) (hsum : m 0 + m 1 + m 2 = Real.pi)
    (hA : ∀ i, A i = ∑ l, (c i l : ℝ) * m l) (hAp : ∀ i, 0 < A i) (hAs : A 0 + A 1 + A 2 = Real.pi)
    (hvc : ∀ l l' : Fin 3, ∑ i, c i l' < ∑ i, c i l →
      ∃ (x : Fin 3 → ℕ) (v : ℕ), (v = 1 ∨ v = 2) ∧ x l < x l' ∧ ∑ k, (x k : ℝ) * m k = v * Real.pi ∧ Rz x)
    (n : ℕ) (hn : 0 < n) (na : Fin 3 → ℕ) (hna : ∀ l, m l = na l * Real.pi / n)
    (hmin : Nat.gcd (na 0) (Nat.gcd (na 1) (na 2)) = 1)
    (hconj : ∀ a b ℓ : Fin 3, a ≠ b → a ≠ ℓ → b ≠ ℓ → (∀ i, c i ℓ = 0) →
      ConjTile n (na a) (na b) (na ℓ) (∑ i, c i a) (∑ i, c i b) (fun w => ∃ x, Rz x ∧ w = (x a, x b, x ℓ)))
    (hkill : ∀ a b ℓ : Fin 3, a ≠ b → a ≠ ℓ → b ≠ ℓ → (∀ i, c i ℓ = 0) → Resid n (na a) (na b) (na ℓ) →
      T3 (A 0) (A 1) (A 2) (m a) (m b) (m ℓ)) :
    (∃ σ : Equiv.Perm (Fin 3), Out51x (m (σ 0)) (m (σ 1)) (m (σ 2)) (A 0) (A 1) (A 2)) ∨
    (∃ a b ℓ : Fin 3, a ≠ b ∧ a ≠ ℓ ∧ b ≠ ℓ ∧ m a = Real.pi / 4 ∧ ∑ i, c i a = 4 ∧ ∑ i, c i b = 0 ∧
      T3 (A 0) (A 1) (A 2) (Real.pi / 4) (Real.pi / 4) (Real.pi / 2)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi := Real.pi_pos
  rcases thm51_frontG m A c hpos hsum hA hAp hAs (fun l l' h => by
      obtain ⟨x, v, hv, hxl, hE, -⟩ := hvc l l' h; exact ⟨x, v, hv, hxl, hE⟩) with
    h | ⟨a, b, ℓ, hab, hal, hbl, hzero, hrow, hqp, h3, hpq, -⟩
  · exact Or.inl (h.imp fun σ hσ => out51x_of_outG hσ)
  have hna_pos : ∀ l, 0 < na l := fun l => Nat.pos_of_ne_zero (fun h0 => by
    have := hpos l; rw [hna l, h0] at this; simp at this)
  have hs' : m a + m b + m ℓ = Real.pi := by
    rw [← sum3 m a b ℓ hab hal hbl, Fin.sum_univ_three]; exact hsum
  have hAe : ∀ i, A i = (c i a : ℝ) * m a + c i b * m b := by
    intro i
    rw [hA i, sum3 (fun l => (c i l : ℝ) * m l) a b ℓ hab hal hbl]
    simp [hzero i]
  have hsum_nat : na a + na b + na ℓ = n := by
    have h1 : ((na a + na b + na ℓ : ℕ) : ℝ) * (Real.pi / n) = ((1 : ℕ) : ℝ) * Real.pi := by
      have := hs'; rw [hna a, hna b, hna ℓ] at this; push_cast
      calc ((na a : ℝ) + na b + na ℓ) * (Real.pi / n) = na a * Real.pi / n + na b * Real.pi / n + na ℓ * Real.pi / n := by ring
        _ = Real.pi := this
        _ = 1 * Real.pi := (one_mul _).symm
    have := nat_eq_of_real hn h1; omega
  have hpq_nat : (∑ i, c i a) * na a + (∑ i, c i b) * na b = n := by
    have h1 : (((∑ i, c i a) * na a + (∑ i, c i b) * na b : ℕ) : ℝ) * (Real.pi / n) = ((1 : ℕ) : ℝ) * Real.pi := by
      have := hpq; rw [hna a, hna b] at this; push_cast at this ⊢
      calc ((∑ x, (c x a : ℝ)) * na a + (∑ x, (c x b : ℝ)) * na b) * (Real.pi / n) =
            (∑ x, (c x a : ℝ)) * (na a * Real.pi / n) + (∑ x, (c x b : ℝ)) * (na b * Real.pi / n) := by ring
        _ = Real.pi := this
        _ = 1 * Real.pi := (one_mul _).symm
    have := nat_eq_of_real hn h1; omega
  by_cases hnot : (∑ i, c i a = 3 ∧ ∑ i, c i b = 0)
  · exact Or.inl (case30 hn m A c na hna a b ℓ hab hal hbl hzero hrow hAe hs' hna_pos hsum_nat hpq_nat hnot (hconj a b ℓ hab hal hbl hzero))
  have hsumℓ : ∑ i, c i ℓ = 0 := Finset.sum_eq_zero (fun i _ => hzero i)
  have vec : ∀ (x : Fin 3 → ℕ) (v : ℕ), ∑ k, (x k : ℝ) * m k = v * Real.pi →
      x a * na a + x b * na b + x ℓ * na ℓ = v * n := by
    intro x v hE
    rw [sum3 (fun k => (x k : ℝ) * m k) a b ℓ hab hal hbl] at hE
    have h1 : ((x a * na a + x b * na b + x ℓ * na ℓ : ℕ) : ℝ) * (Real.pi / n) = (v : ℝ) * Real.pi := by
      rw [← hE, hna a, hna b, hna ℓ]; push_cast; ring
    exact nat_eq_of_real hn h1
  have hlt1 : ∑ i, c i ℓ < ∑ i, c i a := by omega
  obtain ⟨x, v, hv, hxl, hE, hRz⟩ := hvc a ℓ hlt1
  have hR := T51dP.thm51_arith_reductionP (V := fun w => ∃ x, Rz x ∧ w = (x a, x b, x ℓ)) hn (hna_pos a) (hna_pos b) (hna_pos ℓ)
    hsum_nat (gcd_perm hmin a b ℓ hab hal hbl) h3 hqp hnot hpq_nat (hconj a b ℓ hab hal hbl hzero)
    (c 0 a) (c 1 a) (c 2 a) (c 0 b) (c 1 b) (c 2 b) (by simp [Fin.sum_univ_three]) (by simp [Fin.sum_univ_three])
    (by have := hrow 0; omega) (by have := hrow 1; omega) (by have := hrow 2; omega)
    ⟨x a, x b, x ℓ, v, hxl, hv, vec x v hE, x, hRz, rfl⟩
    (fun hq0 => by
      have hlt2 : ∑ i, c i b < ∑ i, c i a := by omega
      obtain ⟨x', v', hv', hxb, hE', hRz'⟩ := hvc a b hlt2
      exact ⟨x' a, x' b, x' ℓ, v', hxb, hv', vec x' v' hE', x', hRz', rfl⟩)
  have htA : ∀ i, A i = (((c i a * na a + c i b * na b : ℕ) : ℤ) : ℝ) * (Real.pi / (n : ℝ)) := by
    intro i; rw [hAe i, hna a, hna b]; push_cast; ring
  have hna0 : (na a : ℝ) ≠ 0 := by exact_mod_cast (hna_pos a).ne'
  rcases hR with ⟨hp4, hq0, hn4, hT⟩ | hN | hRes
  · right
    refine ⟨a, b, ℓ, hab, hal, hbl, ?_, hp4, hq0, ?_⟩
    · rw [hna a, hn4]; push_cast; field_simp
    · have hx : ∀ (k : ℕ), (k : ℝ) * (Real.pi / n) = (((k : ℤ)) : ℝ) * (Real.pi / n) := fun k => by simp
      refine t3_cast (Real.pi / n) (tg (na a) (na b) (c 0 a) (c 1 a) (c 2 a) (c 0 b) (c 1 b) (c 2 b)) (na a) (na a)
        (2 * na a) (A 0) (A 1) (A 2) (Real.pi / 4) (Real.pi / 4) (Real.pi / 2) (htA 0) (htA 1) (htA 2) ?_ ?_ ?_ hT
      · rw [hn4]; push_cast; field_simp <;> ring
      · rw [hn4]; push_cast; field_simp <;> ring
      · rw [hn4]; push_cast; field_simp <;> ring
  · left
    exact outPx_realP hn m A na hna a b ℓ hab hal hbl (tg (na a) (na b) (c 0 a) (c 1 a) (c 2 a) (c 0 b) (c 1 b) (c 2 b))
      (fun i => by fin_cases i <;> simpa [tg] using htA _) hN
  · left
    obtain ⟨σ, e0, e1, e2⟩ := exists_perm3 a b ℓ hab hal hbl
    exact ⟨σ, by rw [e0, e1, e2]; exact Or.inl (hkill a b ℓ hab hal hbl hzero hRes)⟩

end T51d
end Erdos634.Draft.LaczFormal4

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.RG Erdos634.TilePlacement
open Erdos634.Laczkovich.L1990H (modelAngles)
open Erdos634.Laczkovich.L23W (cotFieldS)
open Erdos634.Draft.LaczFormal4 (T3 Out sum3 exists_perm3)
open Erdos634.Draft.LaczFormal4.T51d (Out51x)
open Erdos634.Draft.LaczFormal.T51i4 (third_ne)
open Erdos634.Laczkovich.L23V (T4pi)

namespace Erdos634.Draft.LaczFormal.T51n

variable {N : ℕ}

theorem main_normX (D : SimRD N) (T : Tri) (hreg : D.region = T.carrier)
    (hbase : (T.pts 1 - T.pts 0) 1 = 0) (hup : T.pts 0 1 ≤ T.pts 2 1)
    (hTF : ∀ k v, T.pts k v ∈ cotFieldS (modelAngles D.model))
    (hrat : ∀ l, ∃ q : ℚ, D.model.angleAt l = q * Real.pi) :
    ∃ σ ρ : Equiv.Perm (Fin 3), Out51x (D.model.angleAt (σ 0)) (D.model.angleAt (σ 1)) (D.model.angleAt (σ 2))
      (T.angleAt (ρ 0)) (T.angleAt (ρ 1)) (T.angleAt (ρ 2)) := by
  have hpi := Real.pi_pos
  have hN := Erdos634.Draft.LaczFormal.T51h3.pos_of_region D T hreg
  obtain ⟨c, ρ, idx, hidxA, hc, hT, hvc⟩ := Erdos634.Draft.LaczFormal.T51i1.stile_identity_vtx D T hreg
  have hpos : ∀ l, 0 < D.model.angleAt l := fun l => Erdos634.MarchFlank.cornerAngle_pos D.model l
  have hsum : D.model.angleAt 0 + D.model.angleAt 1 + D.model.angleAt 2 = Real.pi :=
    Erdos634.Draft.LaczFormal.angleAt_sum D.model
  have hAp : ∀ i, 0 < T.angleAt (ρ i) := fun i => Erdos634.MarchFlank.cornerAngle_pos T (ρ i)
  have hAs : T.angleAt (ρ 0) + T.angleAt (ρ 1) + T.angleAt (ρ 2) = Real.pi := by
    have := Equiv.sum_comp ρ (fun k => T.angleAt k)
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at this
    linarith [Erdos634.Draft.LaczFormal.angleAt_sum T]
  obtain ⟨n, na, hn, hna, hmin⟩ := Erdos634.Draft.LaczFormal.T51i1.exists_den (fun l => D.model.angleAt l) hrat hpos hsum
  have hna' : ∀ l, D.model.angleAt l = na l * Real.pi / n := hna
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hna_pos : ∀ l, 0 < na l := fun l => by
    rcases Nat.eq_zero_or_pos (na l) with h | h
    · exfalso; have := hpos l; rw [hna' l, h] at this; simp at this
    · exact h
  have hsumna : na 0 + na 1 + na 2 = n := by
    have h1 : ((na 0 + na 1 + na 2 : ℕ) : ℝ) * (Real.pi / n) = ((1 : ℕ) : ℝ) * Real.pi := by
      push_cast
      calc ((na 0 : ℝ) + na 1 + na 2) * (Real.pi / n)
          = D.model.angleAt 0 + D.model.angleAt 1 + D.model.angleAt 2 := by
            rw [hna' 0, hna' 1, hna' 2]; ring
        _ = Real.pi := hsum
        _ = 1 * Real.pi := (one_mul _).symm
    have := Erdos634.Draft.LaczFormal4.T51d.nat_eq_of_real hn h1
    omega
  have hlt : ∀ l, 0 < na l ∧ na l < n := fun l => by
    have := hna_pos 0; have := hna_pos 1; have := hna_pos 2
    refine ⟨hna_pos l, ?_⟩
    fin_cases l <;> simp <;> omega
  have haA : ∀ l, D.model.angleAt l = Real.pi * na l / n := fun l => by rw [hna' l]; ring
  let Rz : (Fin 3 → ℕ) → Prop := fun x => ∃ X, (∃ j k, (D.tile j).pts k = X) ∧ (∀ j, X ≠ T.pts j) ∧ ∀ l, x l = scnt D idx X l
  have hvc' : ∀ l l' : Fin 3, ∑ i, c i l' < ∑ i, c i l →
      ∃ (x : Fin 3 → ℕ) (v : ℕ), (v = 1 ∨ v = 2) ∧ x l < x l' ∧ ∑ k, (x k : ℝ) * D.model.angleAt k = v * Real.pi ∧ Rz x := by
    intro l l' h
    obtain ⟨X, v, hv, hX1, hX2, hlt', hsm⟩ := hvc l l' h
    exact ⟨fun k => scnt D idx X k, v, hv, hlt', hsm, X, hX1, hX2, fun l => rfl⟩
  have key := Erdos634.Draft.LaczFormal4.T51d.thm51_modulo_conjG Rz (fun l => D.model.angleAt l) (fun i => T.angleAt (ρ i)) c
    hpos hsum hT hAp hAs hvc' n hn na hna hmin
    (fun a b ℓ hab hal hbl hz => Erdos634.Draft.LaczFormal.T51i2.conjTile_geo D hN T hreg hbase hup hTF hn na hlt haA idx hidxA c ρ hc
      a b ℓ hab hal hbl hz Rz (fun x hx => hx))
    (fun a b ℓ hab hal hbl hz hres => Erdos634.Draft.LaczFormal.T51i3.hkill_geo D hN T hreg hbase hup hTF hn na hna'
      (fun i => T.angleAt (ρ i)) ρ (fun i => rfl) hAs c a b ℓ hab hal hbl
      (fun i => by
        show T.angleAt (ρ i) = _
        rw [hT i, sum3 (fun l => (c i l : ℝ) * D.model.angleAt l) a b ℓ hab hal hbl, hz i]; simp) hres)
  rcases key with ⟨σ, hσ⟩ | ⟨a, b, ℓ, hab, hal, hbl, hma, -, -, hT3⟩
  · exact ⟨σ, ρ, hσ⟩
  · -- E1: T is the isosceles right triangle
    have hT3' : T3 (T.angleAt (ρ 0)) (T.angleAt (ρ 1)) (T.angleAt (ρ 2)) (Real.pi / 4) (Real.pi / 4) (Real.pi / 2) := hT3
    have hk : ∃ k, T.angleAt k = Real.pi / 2 := by
      rcases hT3' with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · exact ⟨ρ 2, h2⟩
      · exact ⟨ρ 1, h1⟩
      · exact ⟨ρ 2, h2⟩
      · exact ⟨ρ 1, h1⟩
      · exact ⟨ρ 0, h0⟩
      · exact ⟨ρ 0, h0⟩
    obtain ⟨k, hk⟩ := hk
    have hma : D.model.angleAt a = Real.pi / 4 := hma
    rcases Erdos634.Draft.LaczFormal.T51h5.thm23_of_right_triangle D T hreg k hk with ⟨l0, hl0⟩ | ⟨σ, h4⟩
    · have hal0 : a ≠ l0 := by
        intro h; rw [h, hl0] at hma; linarith
      obtain ⟨x, hxa, hxl⟩ := third_ne a l0 hal0
      obtain ⟨σ, e0, e1, e2⟩ := exists_perm3 a x l0 (Ne.symm hxa) hal0 hxl
      have hs3 := sum3 (fun l => D.model.angleAt l) a x l0 (Ne.symm hxa) hal0 hxl
      rw [Fin.sum_univ_three] at hs3
      have hmx : D.model.angleAt x = Real.pi / 4 := by linarith
      refine ⟨σ, ρ, ?_⟩
      show Out51x (D.model.angleAt (σ 0)) (D.model.angleAt (σ 1)) (D.model.angleAt (σ 2)) _ _ _
      rw [e0, e1, e2, hma, hmx, hl0]
      exact Or.inl hT3'
    · have hv : ∃ i, D.model.angleAt (σ i) = Real.pi / 4 := ⟨σ.symm a, by simpa using hma⟩
      refine ⟨σ, ρ, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, hT3'⟩)))))⟩
      rcases h4 with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · exact Or.inr (Or.inr ⟨h0, h1, h2⟩)
      · exact Or.inl ⟨h0, h1, h2⟩
      · exfalso
        obtain ⟨i, hi⟩ := hv
        fin_cases i <;> simp at hi <;> linarith
      · exact Or.inr (Or.inl ⟨h0, h1, h2⟩)

theorem thm51_similar_exact (D : SimRD N) (T : Tri) (hreg : D.region = T.carrier)
    (hrat : ∀ l, ∃ q : ℚ, D.model.angleAt l = q * Real.pi) :
    ∃ σ ρ : Equiv.Perm (Fin 3), Out51x (D.model.angleAt (σ 0)) (D.model.angleAt (σ 1)) (D.model.angleAt (σ 2))
      (T.angleAt (ρ 0)) (T.angleAt (ρ 1)) (T.angleAt (ρ 2)) := by
  obtain ⟨D', T', hreg', hmodel, hang, hbase, hup, hTF⟩ := Erdos634.Draft.LaczFormal.T51h3.normalize D T hreg
  have := main_normX D' T' hreg' hbase hup hTF (by simpa only [hmodel] using hrat)
  simp only [hmodel, hang] at this
  exact this

/-- **Non-vacuity**: `thm51_similar_exact` applies to the one-tile dissection of the right isosceles triangle `T1` (hypotheses: rational model, region = T1). -/
theorem witness_exact :
    ∃ σ ρ : Equiv.Perm (Fin 3), Out51x
      ((Erdos634.Draft.LaczFormal.T51h6.oneTile Erdos634.Draft.LaczFormal.T51h6.T1).model.angleAt (σ 0))
      ((Erdos634.Draft.LaczFormal.T51h6.oneTile Erdos634.Draft.LaczFormal.T51h6.T1).model.angleAt (σ 1))
      ((Erdos634.Draft.LaczFormal.T51h6.oneTile Erdos634.Draft.LaczFormal.T51h6.T1).model.angleAt (σ 2))
      (Erdos634.Draft.LaczFormal.T51h6.T1.angleAt (ρ 0)) (Erdos634.Draft.LaczFormal.T51h6.T1.angleAt (ρ 1))
      (Erdos634.Draft.LaczFormal.T51h6.T1.angleAt (ρ 2)) :=
  thm51_similar_exact _ _ rfl Erdos634.Draft.LaczFormal.T51i15.T1_rat

end Erdos634.Draft.LaczFormal.T51n

#print axioms Erdos634.Draft.LaczFormal.T51n.thm51_similar_exact
#print axioms Erdos634.Draft.LaczFormal.T51n.witness_exact
#print axioms Erdos634.Draft.LaczFormal4.T51d.case30
