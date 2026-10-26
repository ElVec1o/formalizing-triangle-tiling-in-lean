-- Draft/LaczFormalDM140T51i8.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.1 AS PRINTED (rational angles), part 3: the real-level output `Out51`
--   (the printed cases (i)-(vii), the exact triples) and `thm51_modulo_conjP` (the assembled reduction with the printed output).
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.1), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140T51i7
import Erdos634.Draft.LaczFormalDM140T51i4
import Erdos634.Draft.LaczFormalDM140T51i9

open Erdos634.Draft.LaczFormal.T51i4 (Case7)

namespace Erdos634.Draft.LaczFormal4
namespace T51d
open T51dP

/-- **WARNING (audit CH4 N5): clause (iii) here has the bare first alternative `alpha = pi/3`, strictly WEAKER than the printed list; the exact statement is `T51n.Out51x` / `T51p.Out51p`.**  **Theorem 5.1 (DM 140, p. 89-90), the printed output** for tile angles `(alpha, beta, gamma)` (in this order) and target angles `(a0, a1, a2)` in some order. -/
def Out51 (α β γ a0 a1 a2 : ℝ) : Prop :=
  T3 a0 a1 a2 α β γ ∨ (γ = Real.pi / 2 ∧ T3 a0 a1 a2 α α (2 * β)) ∨
  (T3 a0 a1 a2 (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) ∧
    (α = Real.pi / 3 ∨ (α = Real.pi / 6 ∧ β = Real.pi / 6 ∧ γ = 2 * Real.pi / 3) ∨ (α = Real.pi / 3 ∧ β = Real.pi / 12 ∧ γ = 7 * Real.pi / 12) ∨
      (α = Real.pi / 3 ∧ β = Real.pi / 30 ∧ γ = 19 * Real.pi / 30) ∨ (α = Real.pi / 3 ∧ β = 7 * Real.pi / 30 ∧ γ = 13 * Real.pi / 30))) ∨
  (α = Real.pi / 6 ∧ β = Real.pi / 6 ∧ γ = 2 * Real.pi / 3 ∧ T3 a0 a1 a2 (Real.pi / 6) (Real.pi / 3) (Real.pi / 2)) ∨
  (α = Real.pi / 10 ∧ β = 3 * Real.pi / 10 ∧ γ = 6 * Real.pi / 10 ∧ T3 a0 a1 a2 (3 * Real.pi / 10) (3 * Real.pi / 10) (4 * Real.pi / 10)) ∨
  (α = Real.pi / 10 ∧ β = 2 * Real.pi / 10 ∧ γ = 7 * Real.pi / 10 ∧ T3 a0 a1 a2 (Real.pi / 10) (Real.pi / 10) (8 * Real.pi / 10)) ∨
  (Case7 α β γ ∧ T3 a0 a1 a2 (Real.pi / 4) (Real.pi / 4) (Real.pi / 2))

theorem out51_of_outF {α β γ a0 a1 a2 : ℝ} (h : OutF α β γ a0 a1 a2) : Out51 α β γ a0 a1 a2 := by
  rcases h with h | ⟨e, h⟩ | ⟨e, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨e, h⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨?_, Or.inl e⟩))
    rw [e] at h; exact h

theorem ratio {n x : ℤ} {k j : ℕ} (hn : 0 < n) (hk : 0 < k) (h : (k : ℤ) * x = (j : ℤ) * n) :
    (x : ℝ) * (Real.pi / (n : ℝ)) = (j : ℝ) * Real.pi / (k : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have h' : (k : ℝ) * x = j * n := by exact_mod_cast h
  have hx : (x : ℝ) = j * n / k := by field_simp; linarith
  rw [hx]; field_simp

theorem out51_of_nprint {n a b c : ℤ} (hn : 0 < n) (t : Fin 3 → ℤ) (α β γ a0 a1 a2 : ℝ)
    (hα : α = a * (Real.pi / n)) (hβ : β = b * (Real.pi / n)) (hγ : γ = c * (Real.pi / n))
    (h0 : a0 = t 0 * (Real.pi / n)) (h1 : a1 = t 1 * (Real.pi / n)) (h2 : a2 = t 2 * (Real.pi / n))
    (h : NPrint n a b c t) : Out51 α β γ a0 a1 a2 := by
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
    refine Or.inr (Or.inr (Or.inl ⟨eq3, Or.inr ?_⟩))
    rcases hq with ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩
    · refine Or.inl ⟨?_, ?_, ?_⟩
      · rw [hα, R a 6 1 (by norm_num) (by push_cast; linarith)]; push_cast; ring
      · rw [hβ, R b 6 1 (by norm_num) (by push_cast; linarith)]; push_cast; ring
      · rw [hγ, R c 3 2 (by norm_num) (by push_cast; linarith)]; push_cast; ring
    · refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩)
      · rw [hα, R a 3 1 (by norm_num) (by push_cast; linarith)]; push_cast; ring
      · rw [hβ, R b 12 1 (by norm_num) (by push_cast; linarith)]; push_cast; ring
      · rw [hγ, R c 12 7 (by norm_num) (by push_cast; linarith)]; push_cast; ring
    · refine Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_⟩))
      · rw [hα, R a 3 1 (by norm_num) (by push_cast; linarith)]; push_cast; ring
      · rw [hβ, R b 30 1 (by norm_num) (by push_cast; linarith)]; push_cast; ring
      · rw [hγ, R c 30 19 (by norm_num) (by push_cast; linarith)]; push_cast; ring
    · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_⟩))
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

theorem outP_realP {n : ℕ} (hn : 0 < n) (m A : Fin 3 → ℝ) (na : Fin 3 → ℕ)
    (hna : ∀ l, m l = na l * Real.pi / n) (a b ℓ : Fin 3) (hab : a ≠ b) (hal : a ≠ ℓ) (hbl : b ≠ ℓ)
    (t : Fin 3 → ℤ) (hA : ∀ i, A i = (t i : ℝ) * (Real.pi / (n : ℝ)))
    (h : NPrintP (n : ℤ) (na a) (na b) (na ℓ) t) :
    ∃ σ : Equiv.Perm (Fin 3), Out51 (m (σ 0)) (m (σ 1)) (m (σ 2)) (A 0) (A 1) (A 2) := by
  have hm : ∀ l, m l = (((na l : ℕ) : ℤ) : ℝ) * (Real.pi / (((n : ℤ)) : ℝ)) := fun l => by
    rw [hna l]; push_cast; ring
  have hA' : ∀ i, A i = (t i : ℝ) * (Real.pi / (((n : ℤ)) : ℝ)) := fun i => by rw [hA i]; simp
  have hn' : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have key : ∀ (x y z : Fin 3) (σ : Equiv.Perm (Fin 3)), σ 0 = x → σ 1 = y → σ 2 = z →
      NPrint (n : ℤ) (na x) (na y) (na z) t →
      ∃ σ : Equiv.Perm (Fin 3), Out51 (m (σ 0)) (m (σ 1)) (m (σ 2)) (A 0) (A 1) (A 2) :=
    fun x y z σ e0 e1 e2 hh => ⟨σ, by
      rw [e0, e1, e2]
      exact out51_of_nprint hn' t _ _ _ _ _ _ (hm x) (hm y) (hm z) (hA' 0) (hA' 1) (hA' 2) hh⟩
  rcases h with h | h | h | h | h | h
  · obtain ⟨σ, e0, e1, e2⟩ := exists_perm3 a b ℓ hab hal hbl; exact key a b ℓ σ e0 e1 e2 h
  · obtain ⟨σ, e0, e1, e2⟩ := exists_perm3 a ℓ b hal hab hbl.symm; exact key a ℓ b σ e0 e1 e2 h
  · obtain ⟨σ, e0, e1, e2⟩ := exists_perm3 b a ℓ hab.symm hbl hal; exact key b a ℓ σ e0 e1 e2 h
  · obtain ⟨σ, e0, e1, e2⟩ := exists_perm3 b ℓ a hbl hab.symm hal.symm; exact key b ℓ a σ e0 e1 e2 h
  · obtain ⟨σ, e0, e1, e2⟩ := exists_perm3 ℓ a b hal.symm hbl.symm hab; exact key ℓ a b σ e0 e1 e2 h
  · obtain ⟨σ, e0, e1, e2⟩ := exists_perm3 ℓ b a hbl.symm hal.symm hab.symm; exact key ℓ b a σ e0 e1 e2 h

/-- **Laczkovich, Thm 5.1 (similar pieces, rational angles), modulo the conjugate-tiling data.**
Hypotheses beyond the geometric front-lemma data (`hpos`..`hvc`, all consequences of a similar dissection of a triangle via `RG.stile_identity`):
* `hna`, `hmin`: a least common denominator `n` of the tile angles (`m l = na l * pi / n`, `gcd(na) = 1`);
* `Rz`: an abstract predicate "this vector is the angle-count vector of a vertex of the tiling" carried by `hvc`;
* `hconj` (the content of `TriConjData` + the conjugate angle rule, ingredients C1-C5 of THM51_PLAN, proved in Lean since: `T51i2.conjTile_geo`; audit CH4 N5): for the front-lemma
  role assignment `(a, b, l)` (zero column `l`), the conjugate tilings belonging to all `k` prime to `2n` exist: `ConjTile`;
* `hkill` (for the roles `(a, b, l)` of the front lemma, zero column `l`): the three residue tiles (4,6,14)/24, (4,2,18)/24, (4,10,10)/24 force the target to be a permutation of the tile
  (`T51e.thm51_survivors_dead_of_conj`, `T51g.kill_4_10_10`, conditional on `TriConjData`; discharged by `T51i3.hkill_geo`, audit CH4 N5).
Conclusion: the printed `Out` (i)-(vi) for some ordering of the tile angles, or the case E1 (`m a = pi/4`, `p = 4`, `q = 0`, target `(pi/4,pi/4,pi/2)`:
T is the isosceles right triangle; the printed case (vii) via "Theorem 2.3 and Corollary 10 of [Combinatorica 1990]", NOT formalized here). -/
theorem thm51_modulo_conjP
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
    (∃ σ : Equiv.Perm (Fin 3), Out51 (m (σ 0)) (m (σ 1)) (m (σ 2)) (A 0) (A 1) (A 2)) ∨
    (∃ a b ℓ : Fin 3, a ≠ b ∧ a ≠ ℓ ∧ b ≠ ℓ ∧ m a = Real.pi / 4 ∧ ∑ i, c i a = 4 ∧ ∑ i, c i b = 0 ∧
      T3 (A 0) (A 1) (A 2) (Real.pi / 4) (Real.pi / 4) (Real.pi / 2)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi := Real.pi_pos
  rcases thm51_frontF m A c hpos hsum hA hAp hAs (fun l l' h => by
      obtain ⟨x, v, hv, hxl, hE, -⟩ := hvc l l' h; exact ⟨x, v, hv, hxl, hE⟩) with
    h | ⟨a, b, ℓ, hab, hal, hbl, hzero, hrow, hqp, h3, hnot, hpq, -⟩
  · exact Or.inl (h.imp fun σ hσ => out51_of_outF hσ)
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
    exact outP_realP hn m A na hna a b ℓ hab hal hbl (tg (na a) (na b) (c 0 a) (c 1 a) (c 2 a) (c 0 b) (c 1 b) (c 2 b))
      (fun i => by fin_cases i <;> simpa [tg] using htA _) hN
  · left
    obtain ⟨σ, e0, e1, e2⟩ := exists_perm3 a b ℓ hab hal hbl
    exact ⟨σ, by rw [e0, e1, e2]; exact Or.inl (hkill a b ℓ hab hal hbl hzero hRes)⟩


end T51d
end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.T51d.out51_of_nprint
#print axioms Erdos634.Draft.LaczFormal4.T51d.thm51_modulo_conjP
