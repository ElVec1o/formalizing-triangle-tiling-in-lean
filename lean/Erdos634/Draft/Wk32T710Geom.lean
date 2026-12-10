import Mathlib
import Erdos634.Draft.Wk32T710Arith
import Erdos634.Draft.Wk32L75Print

/-!
# Wk32: Beeson 1206.1974 v9, proof of Theorem 7.10 (ii), "only if", irrational branch (normal position)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v9 Theorem 7.10, Lemma 7.5, Lemma 7.4), Beeson-Rosu, Laczkovich, Zhang, Paliy.

`t710_rat_core`: the rational bookkeeping of the printed proof (`a/b = e/f` in lowest terms, `N/2 = t^2 (e^2 + f^2)`), from
`|AC| = s = x N`, `|AB| = n_a a + n_b b`, `a^2 + b^2 = 1` (all in the scale `c = 1`), via `Wk32.t710_int_core`.
`t710_normal`: for a real dissection in the position of `Lemma75iStmt` (`c = 1`, irrational `alpha`), `N` even, the geometry feeds the core:
`|AC| = 2 a lambda` (Lemma 7.4) is a sum of `c` edges (Lemma 7.5 (ii)), `|AB| = lambda` a sum of `a` and `b` edges (Lemma 7.5 (ii): no `c` edge on `AB`),
`a = x lambda`, `b = z lambda` (Lemma 7.5 (i)).
-/

open scoped Classical

namespace Erdos634.Wk32

open Erdos634.Geometry Erdos634.EdgeWordConversion Erdos634.Draft.TheoremPConditional Erdos634.BeesonMap36 Erdos634.Draft.BeesonFan9
  Erdos634.Draft.BeesonL73 Erdos634.Draft.BeesonL86 Erdos634.Draft.BeesonL88

theorem t710_rat_core {x z : ℚ} {na nb s N : ℕ} (hx : 0 < x) (hz : 0 < z) (hN : 0 < N) (hNe : Even N)
    (hs : (s : ℚ) = x * N) (hB : (na : ℚ) * x + nb * z = 1) (hC : (x ^ 2 + z ^ 2) * N = 2) :
    ∃ e f t : ℕ, 0 < e ∧ 0 < f ∧ 0 < t ∧ N = 2 * t ^ 2 * (e ^ 2 + f ^ 2) ∧ z / x = (f : ℚ) / e := by
  set ρ : ℚ := x / z with hρ
  have hρ0 : 0 < ρ := div_pos hx hz
  set e : ℕ := ρ.num.natAbs with he
  set f : ℕ := ρ.den with hf
  have hcop : Nat.Coprime e f := ρ.reduced
  have hnum : 0 < ρ.num := Rat.num_pos.mpr hρ0
  have he0 : 0 < e := by rw [he]; omega
  have hf0 : 0 < f := ρ.den_pos
  have hef : ρ = (e : ℚ) / f := by
    have h1 := Rat.num_div_den ρ
    have h2 : ((e : ℤ) : ℚ) = (ρ.num : ℚ) := by
      rw [he]; exact_mod_cast Int.natAbs_of_nonneg hnum.le
    rw [← h1]; congr 1; rw [← h2]; simp
  have hf0' : (f : ℚ) ≠ 0 := by exact_mod_cast hf0.ne'
  have he0' : (e : ℚ) ≠ 0 := by exact_mod_cast he0.ne'
  set u : ℚ := z / f with hu
  have hxu : x = e * u := by
    have : x = ρ * z := by rw [hρ]; field_simp
    rw [this, hef, hu]; field_simp
  have hzu : z = f * u := by rw [hu]; field_simp
  have hu0 : 0 < u := div_pos hz (by exact_mod_cast hf0)
  set X : ℕ := na * e + nb * f with hXdef
  have huX : u * X = 1 := by
    rw [hXdef]; push_cast
    have : (na : ℚ) * x + nb * z = u * (na * e + nb * f) := by rw [hxu, hzu]; ring
    linarith
  have hX0 : 0 < X := by
    rcases Nat.eq_zero_or_pos X with h | h
    · rw [h] at huX; simp at huX
    · exact h
  have h1 : s * X = e * N := by
    have : (s : ℚ) * X = e * N := by
      calc (s : ℚ) * X = (e * u * N) * X := by rw [hs, hxu]
        _ = e * N * (u * X) := by ring
        _ = e * N := by rw [huX]; ring
    exact_mod_cast this
  have h2 : (e ^ 2 + f ^ 2) * N = 2 * X ^ 2 := by
    have : ((e : ℚ) ^ 2 + f ^ 2) * N = 2 * X ^ 2 := by
      have hC' : u ^ 2 * ((e : ℚ) ^ 2 + f ^ 2) * N = 2 := by
        rw [hxu, hzu] at hC; linarith [hC]
      calc ((e : ℚ) ^ 2 + f ^ 2) * N = (u * X) ^ 2 * (((e : ℚ) ^ 2 + f ^ 2) * N) := by rw [huX]; ring
        _ = (u ^ 2 * ((e : ℚ) ^ 2 + f ^ 2) * N) * X ^ 2 := by ring
        _ = 2 * X ^ 2 := by rw [hC']
    exact_mod_cast this
  obtain ⟨t, ht0, hNt⟩ := t710_int_core hcop he0 hX0 hN hNe h1 h2
  refine ⟨e, f, t, he0, hf0, ht0, hNt, ?_⟩
  rw [hxu, hzu]; field_simp

theorem sideLen_pos' {N : ℕ} (D : CongruentDissection N) (i : Fin 3) : 0 < sideLen D i := by
  have hne : ∀ i : Fin 3, i ≠ i + 1 := by decide
  exact dist_pos.mpr (fun h => hne i (D.model.indep.injective h))

/-- **Theorem 7.10 (ii) "only if", normal position, irrational `alpha`**: `N = 2 t^2 (e^2 + f^2)` with `b/a = f/e` (`tan beta`). -/
theorem t710_normal {N : ℕ} (D : CongruentDissection N) {lam : ℝ} (hirr : Irrational lam) (hl0 : 0 < lam) (hlam : 2 * lam ^ 2 = N)
    (hpy : sideLen D 0 ^ 2 + sideLen D 1 ^ 2 = sideLen D 2 ^ 2) (hc1 : sideLen D 2 = 1)
    (hiso : dist (D.target.pts 0) (D.target.pts 1) = dist (D.target.pts 1) (D.target.pts 2))
    (hang : D.target.angleAt 0 = D.model.angleAt 0) (hright : D.model.angleAt 1 = Real.pi / 2)
    (hα : IrrPi (D.model.angleAt 2)) (hNe : Even N) :
    ∃ e f t : ℕ, 0 < e ∧ 0 < f ∧ 0 < t ∧ N = 2 * t ^ 2 * (e ^ 2 + f ^ 2) ∧
      sideLen D 1 / sideLen D 0 = (f : ℝ) / e := by
  have hN : 0 < N := by
    have : (0 : ℝ) < N := by rw [← hlam]; positivity
    exact_mod_cast this
  obtain ⟨x, z, hx, hz⟩ := lemma75iStmt_proved D hirr hl0 hlam hpy hc1 hiso hang hright hα
  obtain ⟨h2c, h0n, -⟩ := lemma75ii_proved D hirr hl0 hlam hpy hc1 hiso hang hright hα
  obtain ⟨hAB, hAC⟩ := l74_inputs_shape D hl0 hlam hpy hc1 hiso hang
  have ha0 := sideLen_pos' D 0
  have hb0 := sideLen_pos' D 1
  have hxq : 0 < x := by
    have : (0 : ℝ) < (x : ℝ) * lam := by rw [← hx]; exact ha0
    have : (0 : ℝ) < x := pos_of_mul_pos_left this hl0.le
    exact_mod_cast this
  have hzq : 0 < z := by
    have : (0 : ℝ) < (z : ℝ) * lam := by rw [← hz]; exact hb0
    have : (0 : ℝ) < z := pos_of_mul_pos_left this hl0.le
    exact_mod_cast this
  -- the base AC: s edges of length c = 1
  obtain ⟨n2, E2, -, hon2, -, hsum2⟩ := side_edges_sum hN D 2
  have e21 : (2 : Fin 3) + 1 = 0 := by decide
  rw [e21, hAC] at hsum2
  have hs : (n2 : ℝ) = (x : ℝ) * N := by
    have h1 : ∑ t : Fin n2, elen D (E2 t) = n2 := by
      rw [Finset.sum_congr rfl (fun t _ => h2c _ (hon2 t))]
      simp [hc1]
    have : (n2 : ℝ) = 2 * sideLen D 0 * lam := by rw [← h1, ← hsum2]
    rw [this, hx, ← hlam]; ring
  have hsq : (n2 : ℚ) = x * N := by exact_mod_cast hs
  -- the side AB: edges a or b
  obtain ⟨n0, E0, -, hon0, -, hsum0⟩ := side_edges_sum hN D 0
  have e01 : (0 : Fin 3) + 1 = 1 := by decide
  rw [e01, hAB] at hsum0
  have hcases : ∀ t : Fin n0, elen D (E0 t) = sideLen D 0 ∨ elen D (E0 t) = sideLen D 1 := by
    intro t
    have hne := h0n _ (hon0 t)
    rcases elen_cases D (E0 t) with h | h | h
    · right; exact h
    · exfalso; apply hne
      have : sideLen D 2 = dist (D.model.pts 0) (D.model.pts 2) := by
        show dist (D.model.pts 2) (D.model.pts (2 + 1)) = _
        rw [e21]; exact dist_comm _ _
      rw [h, this]
    · left; exact h
  set na : ℕ := (Finset.univ.filter (fun t : Fin n0 => elen D (E0 t) = sideLen D 0)).card with hna
  set nb : ℕ := (Finset.univ.filter (fun t : Fin n0 => ¬ elen D (E0 t) = sideLen D 0)).card with hnb
  have hsumAB : lam = na * sideLen D 0 + nb * sideLen D 1 := by
    rw [hsum0, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin n0 => elen D (E0 t) = sideLen D 0)]
    congr 1
    · rw [Finset.sum_congr rfl (fun t ht => (Finset.mem_filter.mp ht).2)]
      simp [hna]
    · rw [Finset.sum_congr rfl (fun t ht => by
        have := Finset.mem_filter.mp ht
        exact (hcases t).resolve_left this.2)]
      simp [hnb]
  have hB : (na : ℝ) * x + nb * z = 1 := by
    rw [hx, hz] at hsumAB
    have : lam * 1 = lam * (na * x + nb * z) := by linarith
    exact (mul_left_cancel₀ hl0.ne' this).symm
  have hBq : (na : ℚ) * x + nb * z = 1 := by exact_mod_cast hB
  have hC : (x ^ 2 + z ^ 2) * N = 2 := by
    have : (((x ^ 2 + z ^ 2) * N : ℚ) : ℝ) = 2 := by
      push_cast
      rw [hc1] at hpy
      rw [hx, hz] at hpy
      rw [← hlam]; nlinarith [hpy]
    exact_mod_cast this
  obtain ⟨e, f, t, he, hf, ht, hNt, hzx⟩ := t710_rat_core hxq hzq hN hNe hsq hBq hC
  refine ⟨e, f, t, he, hf, ht, hNt, ?_⟩
  rw [hx, hz]
  have : ((z : ℝ)) / x = (f : ℝ) / e := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) hzx
    push_cast at h
    exact h
  rw [← this]; field_simp

end Erdos634.Wk32

#print axioms Erdos634.Wk32.t710_rat_core
#print axioms Erdos634.Wk32.t710_normal
