import Mathlib
import Erdos634.Draft.Wk32T710Geom
import Erdos634.Draft.Wk32L75Print
import Erdos634.Draft.Wk31T76Print

/-!
# Wk32: Beeson 1206.1974 v9, Theorem 7.10 (ii) "only if", (iv) "only if", (v), Corollary 7.9, from Lemma 7.5

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v9 Theorems 7.6, 7.8, 7.10, Corollary 7.9, Lemmas 7.5, 7.7), Beeson-Rosu, Laczkovich, Zhang, Paliy.
Formalization debt, not progress on the /goal outcomes.

All statements are for a real `CongruentDissection N` (any `N`, reflections, any labelling) with tile angles `(alpha, beta, pi/2)`
(`TileAngles`) and target angles `(beta, beta, 2 alpha)` (`TgtAngles`: isosceles with base angles `beta`; the apex is then `2 alpha`).
* `t710_ii_only_if`: `N/2` a sum of two squares but not a square  =>  `N = 2 (r^2 + p^2)`, `p > 0`, `tan beta = r/p`.
* `t710_iv_only_if`: `N = 6 k^2`, ABC not equilateral  =>  `beta = pi/6`, `alpha = pi/3`.
* `t710_v`: tiling by a right tile, ABC isosceles and not equilateral  =>  one of the clauses (i)-(iv) applies to `N`.
* `c79_printed`: Corollary 7.9, both clauses.
NAMED GAP W32-G2: the printed Theorem 7.8 / Corollary 7.9 / Theorem 7.10 (v) say "isosceles", which includes EQUILATERAL ABC; the printed proof
(Lemma 7.7) assumes non-equilateral.  Here non-equilateral is a hypothesis.  Equilateral ABC with a right tile needs the TT-I Thm 5/7 clause
(`BeesonOther1206I.TT1_Thm7_right`, conditional in the corpus).
-/

open scoped Classical

namespace Erdos634.Wk32

open Erdos634.Geometry Erdos634.EdgeWordConversion Erdos634.Draft.LaczFormal Erdos634.Draft.TheoremPConditional Erdos634.BeesonMap36
  Erdos634.Draft.BeesonL86 Erdos634.Wk31

/-! ### 3-adic obstruction to sums of two squares -/

theorem v3_three_sq {k : ℕ} (hk : 0 < k) : Odd (padicValNat 3 (3 * k ^ 2)) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hk0 : k ≠ 0 := hk.ne'
  rw [padicValNat.mul (by norm_num) (by positivity), padicValNat_self, padicValNat.pow 2 hk0]
  exact ⟨padicValNat 3 k, by ring⟩

theorem v3_six_sq {k : ℕ} (hk : 0 < k) : Odd (padicValNat 3 (6 * k ^ 2)) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hk0 : k ≠ 0 := hk.ne'
  have h2 : padicValNat 3 2 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
  have : 6 * k ^ 2 = 3 * (2 * k ^ 2) := by ring
  rw [this, padicValNat.mul (by norm_num) (by positivity), padicValNat_self,
    padicValNat.mul (by norm_num) (by positivity), h2, padicValNat.pow 2 hk0]
  exact ⟨padicValNat 3 k, by ring⟩

theorem no_sumsq_odd3 {n : ℕ} (hn : 0 < n) (h : Odd (padicValNat 3 n)) : ¬ ∃ x y : ℕ, n = x ^ 2 + y ^ 2 := by
  rintro ⟨x, y, hxy⟩
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hdvd : 3 ∣ n := dvd_of_one_le_padicValNat (by obtain ⟨m, hm⟩ := h; omega)
  have hmem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, hdvd, hn.ne'⟩
  have := (Nat.eq_sq_add_sq_iff.mp ⟨x, y, hxy⟩) 3 hmem (by norm_num)
  exact (Nat.not_even_iff_odd.mpr h) this

/-! ### the normal position, with the side lengths as `sin`, `cos` -/

theorem normal_sides {N : ℕ} (D : CongruentDissection N) {α β : ℝ} (ht : TileAngles D α β (Real.pi / 2))
    (hg : TgtAngles D β β (2 * α)) :
    ∃ D' : CongruentDissection N, sideLen D' 0 ^ 2 + sideLen D' 1 ^ 2 = sideLen D' 2 ^ 2 ∧ sideLen D' 2 = 1 ∧
      dist (D'.target.pts 0) (D'.target.pts 1) = dist (D'.target.pts 1) (D'.target.pts 2) ∧
      D'.target.angleAt 0 = D'.model.angleAt 0 ∧ D'.model.angleAt 1 = Real.pi / 2 ∧ D'.model.angleAt 2 = α ∧
      β = Real.pi / 2 - α ∧ sideLen D' 0 = Real.sin α ∧ sideLen D' 1 = Real.cos α := by
  obtain ⟨D', hright, hc, hiso, hbase, m0, m1, m2, t0, t2, t1⟩ := normal_form D ht hg
  have hsum := D'.model.angleAt_sum
  rw [m0, m1, m2] at hsum
  have hβα : β = Real.pi / 2 - α := by linarith
  have hcirc : Erdos634.Geometry.A1Field.circD D'.model = 1 := by
    have h1 := Erdos634.Geometry.A1Field.oppLen_eq D'.model 1
    have e2 : sideLen D' 2 = D'.model.oppLen 1 := rfl
    rw [← e2, hc, m1, Real.sin_pi_div_two] at h1
    linarith
  have ha : sideLen D' 0 = Real.sin α := by
    have h1 := Erdos634.Geometry.A1Field.oppLen_eq D'.model 2
    have e0 : sideLen D' 0 = D'.model.oppLen 2 := rfl
    rw [← e0, hcirc, m2] at h1
    linarith
  have hb : sideLen D' 1 = Real.cos α := by
    have h1 := Erdos634.Geometry.A1Field.oppLen_eq D'.model 0
    have e1 : sideLen D' 1 = D'.model.oppLen 0 := rfl
    rw [← e1, hcirc, m0, hβα, Real.sin_pi_div_two_sub] at h1
    linarith
  exact ⟨D', hright, hc, hiso, hbase, m1, m2, hβα, ha, hb⟩

theorem sqrt_half_irr {N x y : ℕ} (hxy : N = 2 * (x ^ 2 + y ^ 2)) (hns : ¬ ∃ k : ℕ, N = 2 * k ^ 2) :
    Irrational (Real.sqrt ((N : ℝ) / 2)) := by
  have hn : ¬ IsSquare (x ^ 2 + y ^ 2) := fun ⟨k, hk⟩ => hns ⟨k, by rw [hxy, hk]; ring⟩
  have h := irrational_sqrt_natCast_iff.mpr hn
  have e : (N : ℝ) / 2 = ((x ^ 2 + y ^ 2 : ℕ) : ℝ) := by
    have : (N : ℝ) = 2 * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) := by exact_mod_cast hxy
    push_cast; linarith
  rw [e]; exact h

/-- The irrational branch of Theorem 7.8: from Lemma 7.5, `N` is a sum of two squares. -/
theorem irr_sumsq {N : ℕ} (D : CongruentDissection N) {α β : ℝ} (ht : TileAngles D α β (Real.pi / 2))
    (hg : TgtAngles D β β (2 * α)) (hIrr : IrrPi α) (hirr : Irrational (Real.sqrt ((N : ℝ) / 2))) :
    ∃ u v : ℕ, N = u ^ 2 + v ^ 2 := by
  obtain ⟨D', hright, hc, hiso, hbase, m1, m2, -, -, -⟩ := normal_sides D ht hg
  have hN0 : 0 < N := N_pos D
  have hlam0 : 0 < Real.sqrt ((N : ℝ) / 2) := Real.sqrt_pos.mpr (by positivity)
  have hlam : 2 * Real.sqrt ((N : ℝ) / 2) ^ 2 = N := by
    rw [Real.sq_sqrt (by positivity)]; ring
  obtain ⟨x, z, hx, hz⟩ := lemma75iStmt_proved D' hirr hlam0 hlam hright hc hiso hbase m1 (by rw [m2]; exact hIrr)
  exact sumsq_of_ratmult hN0 hlam (by rw [hright, hc]; norm_num) hx hz

/-! ### Theorem 7.10 (ii), only if -/

theorem t710_ii_only_if {N : ℕ} (D : CongruentDissection N) {α β : ℝ} (ht : TileAngles D α β (Real.pi / 2))
    (hg : TgtAngles D β β (2 * α)) (hsum : ∃ x y : ℕ, N = 2 * (x ^ 2 + y ^ 2)) (hns : ¬ ∃ k : ℕ, N = 2 * k ^ 2) :
    ∃ r p : ℕ, N = 2 * (r ^ 2 + p ^ 2) ∧ 0 < p ∧ Real.tan β = (r : ℝ) / p := by
  have hN0 : 0 < N := N_pos D
  obtain ⟨x0, y0, hxy0⟩ := hsum
  have hNe : Even N := ⟨x0 ^ 2 + y0 ^ 2, by omega⟩
  by_cases hq : ∃ q : ℚ, α = q * Real.pi
  · rcases thm76_printed D ht hg hq with ⟨-, m, hm⟩ | ⟨hsq, hβ⟩ | ⟨k, hk, -⟩
    · exact absurd ⟨m, hm⟩ hns
    · obtain ⟨n, hn⟩ := hsq
      have hn2 : Even n := by
        by_contra h
        rw [Nat.not_even_iff_odd] at h
        have : Odd N := by rw [hn]; exact h.mul h
        exact (Nat.not_even_iff_odd.mpr this) hNe
      obtain ⟨k, hk⟩ := hn2
      have hk0 : 0 < k := by
        by_contra h0
        have : k = 0 := by omega
        subst this
        simp at hk
        rw [hk] at hn
        omega
      refine ⟨k, k, by rw [hn, hk]; ring, hk0, ?_⟩
      rw [hβ, Real.tan_pi_div_four]
      have : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
      field_simp
    · exfalso
      have hk0 : 0 < k := by
        by_contra h0
        have : k = 0 := by omega
        subst this; omega
      exact no_sumsq_odd3 (by positivity) (v3_three_sq hk0) ⟨x0, y0, by omega⟩
  · have hirr := sqrt_half_irr hxy0 hns
    obtain ⟨D', hright, hc, hiso, hbase, m1, m2, hβα, ha, hb⟩ := normal_sides D ht hg
    have hlam0 : 0 < Real.sqrt ((N : ℝ) / 2) := Real.sqrt_pos.mpr (by positivity)
    have hlam : 2 * Real.sqrt ((N : ℝ) / 2) ^ 2 = N := by
      rw [Real.sq_sqrt (by positivity)]; ring
    obtain ⟨e, f, t, he, hf, ht0, hNt, hratio⟩ := t710_normal D' hirr hlam0 hlam hright hc hiso hbase m1
      (by rw [m2]; exact hq) hNe
    refine ⟨t * f, t * e, by rw [hNt]; ring, by positivity, ?_⟩
    rw [Real.tan_eq_sin_div_cos, hβα, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, ← hb, ← ha, hratio]
    have : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
    have : (t : ℝ) ≠ 0 := by exact_mod_cast ht0.ne'
    push_cast
    field_simp

/-! ### Theorem 7.10 (iv), only if -/

theorem equilateral_of_tgt {N : ℕ} {D : CongruentDissection N} {α β : ℝ} (hg : TgtAngles D β β (2 * α))
    (hβ : β = Real.pi / 3) (hα : α = Real.pi / 6) : Equilateral D := by
  obtain ⟨σ, h0, h1, h2⟩ := hg
  intro k
  obtain ⟨j, rfl⟩ := σ.surjective k
  fin_cases j
  · simpa [hβ] using h0
  · simpa [hβ] using h1
  · simp only [Fin.reduceFinMk]
    rw [h2, hα]; ring

theorem t710_iv_only_if {N : ℕ} (D : CongruentDissection N) {α β : ℝ} (ht : TileAngles D α β (Real.pi / 2))
    (hg : TgtAngles D β β (2 * α)) (hne : ¬ Equilateral D) (hN6 : ∃ k : ℕ, N = 6 * k ^ 2) :
    β = Real.pi / 6 ∧ α = Real.pi / 3 := by
  have hN0 : 0 < N := N_pos D
  obtain ⟨k, hk⟩ := hN6
  have hk0 : 0 < k := by
    by_contra h0
    have : k = 0 := by omega
    subst this; omega
  have h3 : ¬ IsSquare (3 * k ^ 2) := by
    rintro ⟨m, hm⟩
    exact no_sumsq_odd3 (by positivity) (v3_three_sq hk0) ⟨m, 0, by rw [hm]; ring⟩
  by_cases hq : ∃ q : ℚ, α = q * Real.pi
  · rcases thm76_printed D ht hg hq with ⟨-, m, hm⟩ | ⟨hsq, hβ⟩ | ⟨k', hk', h | h⟩
    · exact absurd ⟨m, by nlinarith [hm, hk]⟩ h3
    · exfalso
      obtain ⟨n, hn⟩ := hsq
      exact no_sumsq_odd3 hN0 (by rw [hk]; exact v3_six_sq hk0) ⟨n, 0, by rw [hn]; ring⟩
    · exact h
    · exfalso
      exact hne (equilateral_of_tgt hg h.1 h.2)
  · exfalso
    have hirr : Irrational (Real.sqrt ((N : ℝ) / 2)) := by
      have h := irrational_sqrt_natCast_iff.mpr h3
      have e : (N : ℝ) / 2 = ((3 * k ^ 2 : ℕ) : ℝ) := by
        have : (N : ℝ) = 6 * (k : ℝ) ^ 2 := by exact_mod_cast hk
        push_cast; linarith
      rw [e]; exact h
    obtain ⟨u, v, huv⟩ := irr_sumsq D ht hg hq hirr
    exact no_sumsq_odd3 hN0 (by rw [hk]; exact v3_six_sq hk0) ⟨u, v, huv⟩

/-! ### Theorem 7.10 (v) and Corollary 7.9 -/

theorem sumsq_even_half {N x y : ℕ} (hN : N = x ^ 2 + y ^ 2) (hNe : Even N) : ∃ u v : ℕ, N = 2 * (u ^ 2 + v ^ 2) := by
  have hpar : Even x ↔ Even y := by
    have : Even (x ^ 2 + y ^ 2) := hN ▸ hNe
    simpa [Nat.even_add, Nat.even_pow, parity_simps] using this
  rcases le_total y x with h | h
  · have hd : Even (x - y) := (Nat.even_sub h).mpr hpar
    obtain ⟨d, hd⟩ := hd
    have hx : x = y + (d + d) := by omega
    refine ⟨y + d, d, ?_⟩
    rw [hN, hx]; ring
  · have hd : Even (y - x) := (Nat.even_sub h).mpr hpar.symm
    obtain ⟨d, hd⟩ := hd
    have hy : y = x + (d + d) := by omega
    refine ⟨x + d, d, ?_⟩
    rw [hN, hy]; ring

/-- Theorem 7.10 (v), as the exhaustion statement: some clause of (i)-(iv) applies to `N` (`N/2` a square; `N/2` a sum of two squares;
`N` a square; `N = 6 k^2`).  ABC non-equilateral (named gap W32-G2). -/
theorem t710_v {N : ℕ} (D : CongruentDissection N)
    (hiso : ∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j) (hne : ¬ Equilateral D)
    {α β : ℝ} (ht : TileAngles D α β (Real.pi / 2)) :
    (∃ k : ℕ, N = 2 * k ^ 2) ∨ (∃ x y : ℕ, N = 2 * (x ^ 2 + y ^ 2)) ∨ (∃ k : ℕ, N = k ^ 2) ∨ (∃ k : ℕ, N = 6 * k ^ 2) := by
  rcases thm78_proved D hiso hne ht with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨hNe, x, y, hxy⟩
  · exact Or.inr (Or.inr (Or.inl ⟨k, hk⟩))
  · exact Or.inl ⟨k, hk⟩
  · exact Or.inr (Or.inr (Or.inr ⟨k, hk⟩))
  · obtain ⟨u, v, huv⟩ := sumsq_even_half hxy hNe
    exact Or.inr (Or.inl ⟨u, v, huv⟩)

/-- **Printed Corollary 7.9**, both clauses (`N > 2`; ABC isosceles, non-equilateral): `N` is not prime, and `N = 2p`, `p = 3 (mod 4)` prime gives `N = 6`. -/
theorem c79_printed {N : ℕ} (D : CongruentDissection N)
    (hiso : ∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j) (hne : ¬ Equilateral D)
    {α β : ℝ} (ht : TileAngles D α β (Real.pi / 2)) (hN : 2 < N) :
    ¬ N.Prime ∧ ∀ p : ℕ, p.Prime → N = 2 * p → p % 4 = 3 → N = 6 := by
  refine ⟨fun hp => ?_, fun p hp hNp h4 => Erdos634.Draft.BeesonL86.c79_two_proved D hiso hne ht hp hNp h4⟩
  have := Erdos634.BeesonMap24c.c79_prime (thm78_proved D hiso hne ht) hp
  omega

end Erdos634.Wk32

#print axioms Erdos634.Wk32.no_sumsq_odd3
#print axioms Erdos634.Wk32.irr_sumsq
#print axioms Erdos634.Wk32.t710_ii_only_if
#print axioms Erdos634.Wk32.t710_iv_only_if
#print axioms Erdos634.Wk32.t710_v
#print axioms Erdos634.Wk32.c79_printed
