import Mathlib
import Erdos634.Draft.Wk71K

/-!
# Wk87C: Theorem 2.1 existence (ii), (iii) with the balanced pair recorded for every `gamma` (closing task C3 of internal notes)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 48 (2012) 330-372.  `rect_core_reg`, `halfpi_core_reg`, `exist_ii_halfpi_reg`, `exist_iii_halfpi_reg`
are the `Wk70` proofs with three clauses kept in the type: the model angles at the vertices `0, 1, 2` are `alpha, beta, gamma` (so `RegularPQ` balances `alpha` against `beta`).
`exist_ii_reg_all`, `exist_iii_reg_all`: the same for all `gamma` (with `Wk71.exist_ii_reg`, `exist_iii_reg`).  Witness: the 3 x 4 rectangle.
-/

namespace Erdos634.Draft.Wk87

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.TilePlacement Erdos634.Draft.LaczFormal.Thm21 Erdos634.Laczkovich9z6 Erdos634.Draft.LaczFormal.RG
  Erdos634.Draft.Wk69 Erdos634.Draft.Wk70

theorem rect_core_reg (P : ConvPoly 4) (hpg : P.v 0 + P.v 2 = P.v 1 + P.v 3) (hA0 : P.angle 0 = Real.pi / 2) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hs : α + β = Real.pi / 2) (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hpq : (p : ℝ) * P.side 1 * Real.sin β = (q : ℝ) * P.side 0 * Real.sin α) :
    ∃ (N : ℕ) (T : PolyTiling N 4), T.P = P ∧ RegularPQ T.C ∧ shape T.C = ({α, β, Real.pi / 2} : Multiset ℝ) ∧
      angleAt T.C.model 0 = α ∧ angleAt T.C.model 1 = β ∧ angleAt T.C.model 2 = Real.pi / 2 := by
  obtain ⟨T, hTP, hreg, h0, h1, hang⟩ := Erdos634.Laczkovich9z5.para_tiling P hpg p q hp hq
  refine ⟨p * q * 2, T, hTP, hreg, ?_⟩
  suffices H : angleAt T.C.model 0 = α ∧ angleAt T.C.model 1 = β ∧ angleAt T.C.model 2 = Real.pi / 2 by
    refine ⟨?_, H⟩
    unfold shape
    rw [H.1, H.2.1, H.2.2]
    simp only [Multiset.insert_eq_cons]
    rw [Multiset.cons_swap]
    congr 1
    exact Multiset.pair_comm _ _
  have hsum := Erdos634.Draft.LaczFormal.angleAt_sum T.C.model
  have p0 := model_angle_pos' T.C 0
  have p1 := model_angle_pos' T.C 1
  have p2 := model_angle_pos' T.C 2
  rw [hA0] at hang
  have hang2 : T.C.model.angleAt 2 = Real.pi / 2 := hang
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hd1 : 0 < P.side 0 := Erdos634.Laczkovich9z3.side_pos P 0
  have hd2 : 0 < P.side 1 := Erdos634.Laczkovich9z3.side_pos P 1
  have hs1 : P.side 1 = dist (P.v 0) (P.v 3) := by
    unfold ConvPoly.side
    have : P.v 1 - P.v 2 = P.v 0 - P.v 3 := by
      have h2 : P.v 2 = P.v 1 + P.v 3 - P.v 0 := by rw [← hpg]; abel
      rw [h2]; abel
    rw [dist_eq_norm, dist_eq_norm]
    show ‖P.v 1 - P.v 2‖ = ‖P.v 0 - P.v 3‖
    rw [this]
  have hs0 : P.side 0 = dist (P.v 0) (P.v 1) := rfl
  have hsin := sin_ratio_eq T.C
  have sA1 : 0 < Real.sin (T.C.model.angleAt 1) := Real.sin_pos_of_pos_of_lt_pi p1 (by linarith)
  have hl1 : 0 < slen T.C 1 := by rw [h1, ← hs0]; exact div_pos hd1 hpR
  have hl0 : 0 < slen T.C 0 := by rw [h0, ← hs1]; exact div_pos hd2 hqR
  rw [div_eq_div_iff sA1.ne' hl1.ne'] at hsin
  rw [h0, h1, ← hs1, ← hs0] at hsin
  have hA1 : Real.sin (T.C.model.angleAt 1) = Real.cos (T.C.model.angleAt 0) := by
    rw [show T.C.model.angleAt 1 = Real.pi / 2 - T.C.model.angleAt 0 by linarith, Real.sin_pi_div_two_sub]
  have hβc : Real.sin β = Real.cos α := by
    rw [show β = Real.pi / 2 - α by linarith, Real.sin_pi_div_two_sub]
  have E1 : P.side 0 * q * Real.sin (T.C.model.angleAt 0) = P.side 1 * p * Real.sin (T.C.model.angleAt 1) := by
    have e : Real.sin (T.C.model.angleAt 0) * (P.side 0 / p) = P.side 1 / q * Real.sin (T.C.model.angleAt 1) := hsin
    field_simp at e
    linarith
  have hX : (q : ℝ) * P.side 0 * (Real.sin (T.C.model.angleAt 0) * Real.sin β - Real.sin α * Real.sin (T.C.model.angleAt 1)) = 0 := by
    linear_combination Real.sin β * E1 - Real.sin (T.C.model.angleAt 1) * (-hpq)
  have hne : (q : ℝ) * P.side 0 ≠ 0 := by positivity
  have hX' : Real.sin (T.C.model.angleAt 0) * Real.sin β = Real.sin α * Real.sin (T.C.model.angleAt 1) := by
    have := (mul_eq_zero.mp hX).resolve_left hne
    linarith
  rw [hA1, hβc] at hX'
  have hA0 : T.C.model.angleAt 0 = α :=
    sin_sub_eq_zero_angle (by linarith) (by linarith) hα (by linarith) (by linarith)
  have hA1' : T.C.model.angleAt 1 = β := by linarith
  exact ⟨hA0, hA1', hang⟩

theorem halfpi_core_reg {M : ℕ} [NeZero M] (P : ConvPoly M) (hpara : IsPara P) (hall : ∀ k, P.angle k = Real.pi / 2) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hs : α + β = Real.pi / 2) (h1 : Comm (Real.sin α) 1) (h2 : Comm (Real.sin β) 1) (hrat : RationalPoly P) :
    ∃ (N : ℕ) (T : PolyTiling N M), T.P = P ∧ RegularPQ T.C ∧ shape T.C = ({α, β, Real.pi / 2} : Multiset ℝ) ∧
      angleAt T.C.model 0 = α ∧ angleAt T.C.model 1 = β ∧ angleAt T.C.model 2 = Real.pi / 2 := by
  obtain ⟨hM, hpg⟩ := hpara
  subst hM
  have sα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have sβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith [Real.pi_pos])
  have d1 : 0 < P.side 0 := Erdos634.Laczkovich9z3.side_pos P 0
  have d2 : 0 < P.side 1 := Erdos634.Laczkovich9z3.side_pos P 1
  obtain ⟨p, q, hp, hq, hpq⟩ := rat_pq d1 d2 sα sβ (hrat 0 1) h1 h2
  exact rect_core_reg P (hpg 0) (hall 0) hα hβ hs p q hp hq hpq

theorem exist_ii_halfpi_reg {M : ℕ} [NeZero M] (P : ConvPoly M) {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : α + β + γ = Real.pi)
    (h1 : Comm (Real.sin α) (Real.sin γ)) (h2 : Comm (Real.sin β) (Real.sin γ)) (hγ2 : γ = Real.pi / 2)
    (hrat : RationalPoly P) (i j : Fin M) (hij : i ≠ j) (hang : ∀ k, k ≠ i → k ≠ j → P.angle k = γ) (m n : ℕ)
    (hi : P.angle i = m * (α + β)) (hj : P.angle j = n * (α + β)) :
    ∃ (N : ℕ) (T : PolyTiling N M), T.P = P ∧ RegularPQ T.C ∧ shape T.C = ({α, β, γ} : Multiset ℝ) ∧
      angleAt T.C.model 0 = α ∧ angleAt T.C.model 1 = β ∧ angleAt T.C.model 2 = γ := by
  subst hγ2
  have hab : α + β = Real.pi - Real.pi / 2 := by linarith
  rw [hab] at hi hj
  obtain ⟨hpara, hall⟩ := rect_data P i j hij hang m n hi hj
  rw [Real.sin_pi_div_two] at h1 h2
  exact halfpi_core_reg P hpara hall hα hβ (by linarith) h1 h2 hrat

theorem exist_iii_halfpi_reg {M : ℕ} [NeZero M] (P : ConvPoly M) {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : α + β + γ = Real.pi)
    (h1 : Comm (Real.sin α) (Real.sin γ)) (h2 : Comm (Real.sin β) (Real.sin γ)) (hγ2 : γ = Real.pi / 2)
    (hrat : RationalPoly P) (i j : Fin M) (hij : i ≠ j) (hang : ∀ k, k ≠ i → k ≠ j → P.angle k = α + β) (m n : ℕ)
    (hi : P.angle i = m * γ) (hj : P.angle j = n * γ) :
    ∃ (N : ℕ) (T : PolyTiling N M), T.P = P ∧ RegularPQ T.C ∧ shape T.C = ({α, β, γ} : Multiset ℝ) ∧
      angleAt T.C.model 0 = α ∧ angleAt T.C.model 1 = β ∧ angleAt T.C.model 2 = γ := by
  subst hγ2
  have hab : α + β = Real.pi / 2 := by linarith
  have hang' : ∀ k, k ≠ i → k ≠ j → P.angle k = Real.pi / 2 := fun k hki hkj => by rw [hang k hki hkj, hab]
  have hi' : P.angle i = m * (Real.pi - Real.pi / 2) := by rw [hi]; ring
  have hj' : P.angle j = n * (Real.pi - Real.pi / 2) := by rw [hj]; ring
  obtain ⟨hpara, hall⟩ := rect_data P i j hij hang' m n hi' hj'
  rw [Real.sin_pi_div_two] at h1 h2
  exact halfpi_core_reg P hpara hall hα hβ hab h1 h2 hrat


/-- **Theorem 2.1 existence (ii), all `gamma`, regular, with the balanced pair `alpha, beta` at the model vertices `0, 1`.** -/
theorem exist_ii_reg_all {M : ℕ} [NeZero M] (P : ConvPoly M) {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hs : α + β + γ = Real.pi)
    (h1 : Comm (Real.sin α) (Real.sin γ)) (h2 : Comm (Real.sin β) (Real.sin γ))
    (hrat : RationalPoly P) (i j : Fin M) (hij : i ≠ j) (hang : ∀ k, k ≠ i → k ≠ j → P.angle k = γ) (m n : ℕ)
    (hi : P.angle i = m * (α + β)) (hj : P.angle j = n * (α + β)) :
    ∃ (N : ℕ) (T : PolyTiling N M), T.P = P ∧ RegularPQ T.C ∧ shape T.C = ({α, β, γ} : Multiset ℝ) ∧
      angleAt T.C.model 0 = α ∧ angleAt T.C.model 1 = β ∧ angleAt T.C.model 2 = γ := by
  by_cases hγ2 : γ = Real.pi / 2
  · have h := exist_ii_halfpi_reg P hα hβ hs h1 h2 hγ2 hrat i j hij hang m n hi hj
    exact h
  · exact Erdos634.Draft.Wk71.exist_ii_reg P hα hβ hγ hs h1 h2 hγ2 hrat i j hij hang m n hi hj

/-- **Theorem 2.1 existence (iii), all `gamma`, same.** -/
theorem exist_iii_reg_all {M : ℕ} [NeZero M] (P : ConvPoly M) {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hs : α + β + γ = Real.pi)
    (h1 : Comm (Real.sin α) (Real.sin γ)) (h2 : Comm (Real.sin β) (Real.sin γ))
    (hrat : RationalPoly P) (i j : Fin M) (hij : i ≠ j) (hang : ∀ k, k ≠ i → k ≠ j → P.angle k = α + β) (m n : ℕ)
    (hi : P.angle i = m * γ) (hj : P.angle j = n * γ) :
    ∃ (N : ℕ) (T : PolyTiling N M), T.P = P ∧ RegularPQ T.C ∧ shape T.C = ({α, β, γ} : Multiset ℝ) ∧
      angleAt T.C.model 0 = α ∧ angleAt T.C.model 1 = β ∧ angleAt T.C.model 2 = γ := by
  by_cases hγ2 : γ = Real.pi / 2
  · have h := exist_iii_halfpi_reg P hα hβ hs h1 h2 hγ2 hrat i j hij hang m n hi hj
    exact h
  · exact Erdos634.Draft.Wk71.exist_iii_reg P hα hβ hγ hs h1 h2 hγ2 hrat i j hij hang m n hi hj

/-- witness at `gamma = pi/2` through the unified form: the 3 x 4 rectangle -/
theorem exist_ii_reg_all_rect34 : ∃ (N : ℕ) (T : PolyTiling N 4), T.P = Erdos634.Laczkovich9y.rect34.P ∧ RegularPQ T.C ∧
    shape T.C = ({Real.arcsin (3 / 5), Real.pi / 2 - Real.arcsin (3 / 5), Real.pi / 2} : Multiset ℝ) ∧
    angleAt T.C.model 0 = Real.arcsin (3 / 5) ∧ angleAt T.C.model 1 = Real.pi / 2 - Real.arcsin (3 / 5) ∧
    angleAt T.C.model 2 = Real.pi / 2 := by
  have hα0 : 0 < Real.arcsin (3 / 5) := Real.arcsin_pos.mpr (by norm_num)
  have hα1 : Real.arcsin (3 / 5) < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr (by norm_num)
  have h35 : Real.sin (Real.arcsin (3 / 5)) = 3 / 5 := Real.sin_arcsin (by norm_num) (by norm_num)
  have hβs : Real.sin (Real.pi / 2 - Real.arcsin (3 / 5)) = 4 / 5 := by
    rw [Real.sin_pi_div_two_sub, Real.cos_arcsin]
    have : (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  refine exist_ii_reg_all Erdos634.Laczkovich9y.rect34.P (α := Real.arcsin (3 / 5)) (β := Real.pi / 2 - Real.arcsin (3 / 5)) (γ := Real.pi / 2)
    hα0 (by linarith) (by positivity) (by ring) ⟨5, 3, by norm_num, by norm_num, by rw [h35, Real.sin_pi_div_two]; norm_num⟩
    ⟨5, 4, by norm_num, by norm_num, by rw [hβs, Real.sin_pi_div_two]; norm_num⟩ Erdos634.Laczkovich9y.rect34_rational
    0 1 (by decide) (fun k hk0 hk1 => by rw [Erdos634.Laczkovich9y.rect34_angle]) 1 1 ?_ ?_
  · rw [Erdos634.Laczkovich9y.rect34_angle]; push_cast; ring
  · rw [Erdos634.Laczkovich9y.rect34_angle]; push_cast; ring

end Erdos634.Draft.Wk87

#print axioms Erdos634.Draft.Wk87.exist_ii_reg_all
#print axioms Erdos634.Draft.Wk87.exist_iii_reg_all
#print axioms Erdos634.Draft.Wk87.exist_ii_reg_all_rect34
