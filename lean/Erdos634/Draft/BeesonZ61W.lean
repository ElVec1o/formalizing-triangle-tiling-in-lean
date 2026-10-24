import Mathlib
import Erdos634.Draft.BeesonZ61C
import Erdos634.R143TilingBridge

/-!
# Beeson-Zhang Table 2 / Lemma 3.5 equation (1): witness on the kernel-checked 143-tiling of `(39,49,55)` by `(3,5,7)`

NOTE, UNAUDITED.  Credit: Beeson-Zhang (arXiv 2604.01314v1, Table 2, proof of Lemma 3.5), Beeson-Rosu, Laczkovich, Paliy, Zhang.
Formalization debt, not progress on the /goal outcomes.

All hypotheses of `BeesonZ61C.balance_real` are satisfied on the 143-tiling: labelling `rho = addRight 2` (`mA 2 = alpha`, `mA 0 = beta`, `mA 1 = gamma`),
`gamma = 2 pi / 3` (cosine `-1/2`), `alpha` irrational multiple of `pi` (Niven), and every target angle is acute (squared sides `298116, 470596, 592900`,
`592900 < 298116 + 470596`), hence `< gamma`, which gives `hγ0` via `hγ0_of_acute`.  Conclusion: a vertex census `cnt` of the 143-tiling with totals
`143` and `C - S = 2 S2 + 1`.  The census itself is not computed here (no table of the 143 vertices exists in Lean); it is existential.
-/

namespace Erdos634.Draft.BeesonZ61

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Draft.BeesonZ22

theorem acute_of_sq (p1 p2 p3 : Plane) (h : dist p1 p3 ^ 2 < dist p1 p2 ^ 2 + dist p3 p2 ^ 2) :
    EuclideanGeometry.angle p1 p2 p3 < Real.pi / 2 := by
  by_contra hge
  push_neg at hge
  have hc : Real.cos (EuclideanGeometry.angle p1 p2 p3) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [EuclideanGeometry.angle_le_pi p1 p2 p3, Real.pi_pos])
  have hl := EuclideanGeometry.law_cos p1 p2 p3
  have h1 : 0 ≤ dist p1 p2 * dist p3 p2 := mul_nonneg dist_nonneg dist_nonneg
  nlinarith [mul_nonneg h1 (neg_nonneg.mpr hc)]

theorem balance_real_witness_143 :
    ∃ D : CongruentDissection 143, ∃ cnt : VT → ℕ, (3 + ∑ t, cnt t * t.a = 143) ∧ (3 + ∑ t, cnt t * t.b = 143) ∧
      (∑ t, cnt t * t.g = 143) ∧ (cnt .center : ℤ) - (cnt .star + cnt .gstar) = 2 * cnt .dstar + 1 := by
  obtain ⟨D, t1, t2, t3, m1, m2, m3⟩ := Erdos634.R143TilingBridge.r143_dissection_shape
  set P0 := D.model.pts 0; set P1 := D.model.pts 1; set P2 := D.model.pts 2
  have d01 : dist P0 P1 = 42 := by
    have := dist_nonneg (x := P0) (y := P1)
    nlinarith [sq_nonneg (dist P0 P1 - 42), sq_nonneg (dist P0 P1 + 42)]
  have d12 : dist P1 P2 = 70 := by
    have := dist_nonneg (x := P1) (y := P2)
    nlinarith [sq_nonneg (dist P1 P2 - 70), sq_nonneg (dist P1 P2 + 70)]
  have d20 : dist P2 P0 = 98 := by
    have := dist_nonneg (x := P2) (y := P0)
    nlinarith [sq_nonneg (dist P2 P0 - 98), sq_nonneg (dist P2 P0 + 98)]
  have d02 : dist P0 P2 = 98 := by rw [dist_comm]; exact d20
  have d21 : dist P2 P1 = 70 := by rw [dist_comm]; exact d12
  -- cos alpha = 13/14 where alpha = angle P0 P2 P1
  have lc1 := EuclideanGeometry.law_cos P0 P2 P1
  rw [d01, d02, d12] at lc1
  have cosα : Real.cos (EuclideanGeometry.angle P0 P2 P1) = 13 / 14 := by linarith
  have lc2 := EuclideanGeometry.law_cos P0 P1 P2
  rw [d02, d01, d21] at lc2
  have cosγ : Real.cos (EuclideanGeometry.angle P0 P1 P2) = -1 / 2 := by linarith
  have hγ : EuclideanGeometry.angle P0 P1 P2 = Real.pi * (2 / 3) := by
    have h23 : Real.cos (Real.pi * (2 / 3)) = -1 / 2 := by
      have := Real.cos_pi_sub (Real.pi / 3)
      rw [Real.cos_pi_div_three] at this
      rw [show Real.pi * (2 / 3) = Real.pi - Real.pi / 3 by ring, this]; norm_num
    apply Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩
    rw [cosγ, h23]
  set α := EuclideanGeometry.angle P0 P2 P1 with hαdef
  have hne : P0 ≠ P2 := by intro h; rw [h, dist_self] at d02; norm_num at d02
  have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (p₁ := P2) (p₂ := P0) P1 hne
  have hcomm : EuclideanGeometry.angle P1 P2 P0 = α := EuclideanGeometry.angle_comm _ _ _
  have hβ : EuclideanGeometry.angle P2 P0 P1 = Real.pi / 3 - α := by
    rw [hγ, hcomm] at hsum; linarith
  have hαirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi := by
    rintro ⟨r, hr⟩
    have h := niven_angle_eq (θ := α) ⟨r, hr⟩ ⟨13 / 14, by rw [cosα]; norm_num⟩
      ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    have c3 : Real.cos (Real.pi * (2 / 3)) = -1 / 2 := by
      have := Real.cos_pi_sub (Real.pi / 3)
      rw [Real.cos_pi_div_three] at this
      rw [show Real.pi * (2 / 3) = Real.pi - Real.pi / 3 by ring, this]; norm_num
    rcases h with h | h | h | h | h <;> rw [h] at cosα <;>
      simp [Real.cos_pi_div_three, Real.cos_pi_div_two, c3] at cosα <;> norm_num at cosα
  have e1 : (1 + 2 : Fin 3) = 0 := by decide
  have e2 : (2 + 2 : Fin 3) = 1 := by decide
  have e3 : (0 + 2 : Fin 3) = 2 := by decide
  have hmA2 : mA D 2 = α := by
    show EuclideanGeometry.angle (D.model.pts (2 + 1)) (D.model.pts 2) (D.model.pts (2 + 2)) = α
    have : (2 + 1 : Fin 3) = 0 := by decide
    rw [this, e2]
  have hmA1 : mA D 1 = Real.pi * (2 / 3) := by
    show EuclideanGeometry.angle (D.model.pts (1 + 1)) (D.model.pts 1) (D.model.pts (1 + 2)) = _
    have : (1 + 1 : Fin 3) = 2 := by decide
    rw [this, e1, ← hγ, EuclideanGeometry.angle_comm]
  have hmA1' : mA D 1 = 2 * Real.pi / 3 := by rw [hmA1]; ring
  have hlt : ∀ c, tA D c < mA D ((Equiv.addRight (2 : Fin 3)) 2) := by
    have hρ2 : (Equiv.addRight (2 : Fin 3)) 2 = 1 := by decide
    rw [hρ2, hmA1']
    have hh : Real.pi / 2 < 2 * Real.pi / 3 := by linarith [Real.pi_pos]
    have s01 : dist (D.target.pts 0) (D.target.pts 1) ^ 2 = 298116 := t1
    have s12 : dist (D.target.pts 1) (D.target.pts 2) ^ 2 = 470596 := t2
    have s20 : dist (D.target.pts 2) (D.target.pts 0) ^ 2 = 592900 := t3
    have s10 : dist (D.target.pts 1) (D.target.pts 0) ^ 2 = 298116 := by rw [dist_comm]; exact s01
    have s21 : dist (D.target.pts 2) (D.target.pts 1) ^ 2 = 470596 := by rw [dist_comm]; exact s12
    have s02 : dist (D.target.pts 0) (D.target.pts 2) ^ 2 = 592900 := by rw [dist_comm]; exact s20
    intro c
    fin_cases c
    · have := acute_of_sq (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) (by rw [s12, s10, s20]; norm_num)
      exact lt_trans this hh
    · have := acute_of_sq (D.target.pts 2) (D.target.pts 1) (D.target.pts 0) (by rw [s20, s21, s01]; norm_num)
      exact lt_trans this hh
    · have := acute_of_sq (D.target.pts 0) (D.target.pts 2) (D.target.pts 1) (by rw [s01, s02, s12]; norm_num)
      exact lt_trans this hh
  have hρ0 : (Equiv.addRight (2 : Fin 3)) 0 = 2 := by decide
  have hρ2 : (Equiv.addRight (2 : Fin 3)) 2 = 1 := by decide
  obtain ⟨cnt, h1, h2, h3, h4⟩ := balance_real D (Equiv.addRight (2 : Fin 3)) (by rw [hρ2]; exact hmA1')
    (by rw [hρ0, hmA2]; exact fun r hr => hαirr ⟨r, hr⟩) (hγ0_of_acute D _ hlt)
  exact ⟨D, cnt, h1, h2, h3, h4⟩

#print axioms balance_real_witness_143

end Erdos634.Draft.BeesonZ61
