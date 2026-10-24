import Mathlib
import Erdos634.Draft.BeesonOther1206H
import Erdos634.Draft.BeesonOther1206H3
import Erdos634.Draft.BeesonOther1206K

/-!
# Beeson TT-II (arXiv 1206.2230), the `d`-matrix equation (18) of Section 7.2

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.2230 Section 7.2, equation (18)), Beeson-Rosu (side-chain layer), Laczkovich, Zhang, Herdt, Rosu, Paliy.

Setting: tile `T` with angles `alpha, beta, gamma = pi - alpha - beta` at model vertices `0, 1, 2`, sides `a = |12|`, `b = |02|`, `c = |01|`
(opposite `alpha, beta, gamma`); target `ABC` with angles `2 alpha, beta, alpha + beta` at target vertices `0, 1, 2` (so `A = 0, B = 1, C = 2`);
`X = |BC|`, `Y = |CA|`, `Z = |AB|`.  The printed paper does not assume `alpha < beta`; here the case `a < b < c` (`alpha < beta`)
is the core (`tt2_dmat18`), the case `b < a < c` follows by swapping the model vertices `0, 1` (`tt2_dmat18_swap`).
Conclusion = (18): `X = p a + d b + e c`, `Y = g a + m b + f c`, `Z = h a + l b + r c` with natural entries, `e, f, r >= 1` (Lemma 9, via `tt2_l9`),
and `X = lam a t`, `Y = lam b`, `Z = lam c` with `t = 2 cos alpha`, `lam > 0`.
The hypothesis `3 alpha + 2 beta = pi` is the angle sum of the target (automatic in any real instance).
-/

open scoped Classical

namespace Erdos634.Draft.BeesonOther1206K2

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Geometry.Dissection Erdos634.SideWall Erdos634.TilePlacement Erdos634.Placement
  Erdos634.Draft.BeesonFan9 Erdos634.Draft.TheoremPConditional

variable {N : ℕ}

theorem tt2_dmat18 (hN : 0 < N) (D : CongruentDissection N) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (h : 3 * α + 2 * β = Real.pi)
    (hm0 : D.model.angleAt 0 = α) (hm1 : D.model.angleAt 1 = β) (hm2 : D.model.angleAt 2 = Real.pi - α - β)
    (ht0 : D.target.angleAt 0 = 2 * α) (ht1 : D.target.angleAt 1 = β) (ht2 : D.target.angleAt 2 = α + β)
    (hab : dist (D.model.pts 1) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 2))
    (hbc : dist (D.model.pts 0) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 1)) :
    ∃ p d e g m f h' l r : ℕ, ∃ lam : ℝ, 0 < lam ∧ 1 ≤ e ∧ 1 ≤ f ∧ 1 ≤ r ∧
      dist (D.target.pts 1) (D.target.pts 2) =
        p * dist (D.model.pts 1) (D.model.pts 2) + d * dist (D.model.pts 0) (D.model.pts 2) + e * dist (D.model.pts 0) (D.model.pts 1) ∧
      dist (D.target.pts 2) (D.target.pts 0) =
        g * dist (D.model.pts 1) (D.model.pts 2) + m * dist (D.model.pts 0) (D.model.pts 2) + f * dist (D.model.pts 0) (D.model.pts 1) ∧
      dist (D.target.pts 0) (D.target.pts 1) =
        h' * dist (D.model.pts 1) (D.model.pts 2) + l * dist (D.model.pts 0) (D.model.pts 2) + r * dist (D.model.pts 0) (D.model.pts 1) ∧
      dist (D.target.pts 1) (D.target.pts 2) = lam * (dist (D.model.pts 1) (D.model.pts 2) * (2 * Real.cos α)) ∧
      dist (D.target.pts 2) (D.target.pts 0) = lam * dist (D.model.pts 0) (D.model.pts 2) ∧
      dist (D.target.pts 0) (D.target.pts 1) = lam * dist (D.model.pts 0) (D.model.pts 1) := by
  have hαπ : α < Real.pi := by linarith
  have hβπ : β < Real.pi := by linarith
  have sα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα hαπ
  have sβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ hβπ
  have hγ : Real.sin (Real.pi - α - β) = Real.sin (α + β) := by
    rw [show Real.pi - α - β = Real.pi - (α + β) by ring, Real.sin_pi_sub]
  -- law of sines
  have M01 := Erdos634.Draft.RSBArea.law_sines D.model 0 1
  have M12 := Erdos634.Draft.RSBArea.law_sines D.model 1 2
  have T01 := Erdos634.Draft.RSBArea.law_sines D.target 0 1
  have T12 := Erdos634.Draft.RSBArea.law_sines D.target 1 2
  have o0 : D.model.oppLen 0 = dist (D.model.pts 1) (D.model.pts 2) := rfl
  have o1 : D.model.oppLen 1 = dist (D.model.pts 0) (D.model.pts 2) := by
    show dist (D.model.pts 2) (D.model.pts 0) = _; exact dist_comm _ _
  have o2 : D.model.oppLen 2 = dist (D.model.pts 0) (D.model.pts 1) := rfl
  have q0 : D.target.oppLen 0 = dist (D.target.pts 1) (D.target.pts 2) := rfl
  have q1 : D.target.oppLen 1 = dist (D.target.pts 2) (D.target.pts 0) := rfl
  have q2 : D.target.oppLen 2 = dist (D.target.pts 0) (D.target.pts 1) := rfl
  rw [o0, o1, hm1, hm0] at M01
  rw [o1, o2, hm2, hm1, hγ] at M12
  rw [q0, q1, ht1, ht0] at T01
  rw [q1, q2, ht2, ht1] at T12
  have s2 : Real.sin (2 * α) = 2 * Real.sin α * Real.cos α := Real.sin_two_mul α
  -- side counts
  obtain ⟨-, -, p, d, e, -, -, -, hX, -, he, -, -⟩ := side_counts hN D 1 hab hbc
  obtain ⟨-, -, g, m, f, -, -, -, hY, -, hf, -, -⟩ := side_counts hN D 2 hab hbc
  obtain ⟨-, -, h', l, r, -, -, -, hZ, -, hr, -, -⟩ := side_counts hN D 0 hab hbc
  have e1 : (1 : Fin 3) + 1 = 2 := rfl
  have e2 : (2 : Fin 3) + 1 = 0 := rfl
  have e0 : (0 : Fin 3) + 1 = 1 := rfl
  rw [e1] at hX
  rw [e2] at hY
  rw [e0] at hZ
  -- Lemma 9: each side carries a c edge
  have hT : TgtAngles D (2 * α) β (α + β) := ⟨1, ht0, ht1, ht2⟩
  have c9 := fun k => Erdos634.Draft.BeesonOther1206H3.tt2_l9 hN D α β hα hβ h hm2 hT k
  have hE : ∀ k : Fin 3, ∃ e' : Fin N × Fin 3, OnSide D k e' ∧ elen D e' = dist (D.model.pts 0) (D.model.pts 1) := by
    intro k
    obtain ⟨i, a, h1, h2, h3⟩ := c9 k
    exact ⟨(i, a), ⟨h1, h2⟩, h3⟩
  have he1 : 1 ≤ e := by
    obtain ⟨e', h1, h2⟩ := hE 1; exact he e' h1 h2
  have hf1 : 1 ≤ f := by
    obtain ⟨e', h1, h2⟩ := hE 2; exact hf e' h1 h2
  have hr1 : 1 ≤ r := by
    obtain ⟨e', h1, h2⟩ := hE 0; exact hr e' h1 h2
  -- positivity of the model sides
  set a := dist (D.model.pts 1) (D.model.pts 2) with ha
  set b := dist (D.model.pts 0) (D.model.pts 2) with hb
  set c := dist (D.model.pts 0) (D.model.pts 1) with hc
  set X := dist (D.target.pts 1) (D.target.pts 2) with hXd
  set Y := dist (D.target.pts 2) (D.target.pts 0) with hYd
  set Z := dist (D.target.pts 0) (D.target.pts 1) with hZd
  have ha0 : 0 ≤ a := dist_nonneg
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  set lam := Y / b with hlam
  have hYl : Y = lam * b := by rw [hlam]; field_simp
  have hZl : Z = lam * c := by
    have : Z * b = Y * c := by
      have h1 : Z * b * Real.sin β = Y * c * Real.sin β := by
        linear_combination (-b) * T12 + Y * M12
      exact mul_right_cancel₀ sβ.ne' h1
    rw [hlam]; field_simp; linarith
  have hXl : X = lam * (a * (2 * Real.cos α)) := by
    have : X * b = Y * (a * (2 * Real.cos α)) := by
      have h1 : X * b * Real.sin β = Y * (a * (2 * Real.cos α)) * Real.sin β := by
        rw [s2] at T01
        linear_combination b * T01 - 2 * Y * Real.cos α * M01
      exact mul_right_cancel₀ sβ.ne' h1
    rw [hlam]; field_simp; linarith
  have hZpos : 0 < Z := by
    rw [hZ]
    have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    have h2 : 0 ≤ (h' : ℝ) * a + l * b := by positivity
    have h3 : (1 : ℝ) * c ≤ r * c := mul_le_mul_of_nonneg_right h1 hc0.le
    linarith
  have hlpos : 0 < lam := by
    by_contra hn
    have : lam * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) hc0.le
    linarith
  exact ⟨p, d, e, g, m, f, h', l, r, lam, hlpos, he1, hf1, hr1, hX, hY, hZ, hXl, hYl, hZl⟩

#print axioms tt2_dmat18

end Erdos634.Draft.BeesonOther1206K2
