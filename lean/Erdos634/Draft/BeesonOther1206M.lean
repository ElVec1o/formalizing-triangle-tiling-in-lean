import Mathlib
import Erdos634.Draft.BeesonOther1206K2

/-!
# Beeson TT-II (arXiv 1206.2230), equation (18), the case `beta < alpha`

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.2230 Section 7.2), Beeson-Rosu (side-chain layer), Laczkovich, Zhang, Herdt, Rosu, Paliy.

`tt2_dmat18` (K2) treats `a < b < c` (`alpha < beta`).  Here `b < a < c` (`beta < alpha`): the side-count theorem `side_counts` needs the model
vertices ordered by side length, so it is applied to the dissection with model vertices `0, 1` swapped (`relabelModel`), and the first two columns
of the count rows are exchanged back (`side_counts_swap`).  The conclusion is literally that of `tt2_dmat18`.  (`a = b`, i.e. `alpha = beta = pi/5`, is not covered.)
-/

open scoped Classical

namespace Erdos634.Draft.BeesonOther1206M

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Geometry.Dissection Erdos634.SideWall Erdos634.TilePlacement Erdos634.Placement
  Erdos634.Draft.BeesonFan9 Erdos634.Draft.TheoremPConditional

variable {N : ℕ}

theorem side_counts_swap (hN : 0 < N) (D : CongruentDissection N) (k : Fin 3)
    (hba : dist (D.model.pts 0) (D.model.pts 2) < dist (D.model.pts 1) (D.model.pts 2))
    (hac : dist (D.model.pts 1) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 1)) :
    ∃ p d r : ℕ,
      dist (D.target.pts k) (D.target.pts (k + 1)) =
        p * dist (D.model.pts 1) (D.model.pts 2) + d * dist (D.model.pts 0) (D.model.pts 2) + r * dist (D.model.pts 0) (D.model.pts 1) ∧
      (∀ e, OnSide D k e → elen D e = dist (D.model.pts 0) (D.model.pts 1) → 1 ≤ r) := by
  have s0 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
  have s1 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
  have s2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  have hab' : dist ((D.relabelModel (Equiv.swap 0 1)).model.pts 1) ((D.relabelModel (Equiv.swap 0 1)).model.pts 2) <
      dist ((D.relabelModel (Equiv.swap 0 1)).model.pts 0) ((D.relabelModel (Equiv.swap 0 1)).model.pts 2) := by
    simp only [CongruentDissection.relabelModel_model_pts, s0, s1, s2]; exact hba
  have hbc' : dist ((D.relabelModel (Equiv.swap 0 1)).model.pts 0) ((D.relabelModel (Equiv.swap 0 1)).model.pts 2) <
      dist ((D.relabelModel (Equiv.swap 0 1)).model.pts 0) ((D.relabelModel (Equiv.swap 0 1)).model.pts 1) := by
    simp only [CongruentDissection.relabelModel_model_pts, s0, s1, s2]; rw [dist_comm (D.model.pts 1) (D.model.pts 0)]; exact hac
  obtain ⟨-, -, p', q', r', -, -, -, hX, -, he, -, -⟩ := side_counts hN (D.relabelModel (Equiv.swap 0 1)) k hab' hbc'
  simp only [CongruentDissection.relabelModel_model_pts, s0, s1, s2] at hX he
  rw [dist_comm (D.model.pts 1) (D.model.pts 0)] at hX he
  refine ⟨q', p', r', ?_, ?_⟩
  · have : D.target = (D.relabelModel (Equiv.swap 0 1)).target := rfl
    rw [this]; rw [hX]; ring
  · intro e h1 h2
    exact he e h1 h2

theorem tt2_dmat18_swap (hN : 0 < N) (D : CongruentDissection N) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (h : 3 * α + 2 * β = Real.pi)
    (hm0 : D.model.angleAt 0 = α) (hm1 : D.model.angleAt 1 = β) (hm2 : D.model.angleAt 2 = Real.pi - α - β)
    (ht0 : D.target.angleAt 0 = 2 * α) (ht1 : D.target.angleAt 1 = β) (ht2 : D.target.angleAt 2 = α + β)
    (hba : dist (D.model.pts 0) (D.model.pts 2) < dist (D.model.pts 1) (D.model.pts 2))
    (hac : dist (D.model.pts 1) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 1)) :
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
  obtain ⟨p, d, e, hX, he⟩ := side_counts_swap hN D 1 hba hac
  obtain ⟨g, m, f, hY, hf⟩ := side_counts_swap hN D 2 hba hac
  obtain ⟨h', l, r, hZ, hr⟩ := side_counts_swap hN D 0 hba hac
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
  have hc0 : 0 < c := by linarith
  have hb0 : 0 < b := by
    have sγ : 0 < Real.sin (α + β) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h12 : b * Real.sin (α + β) = c * Real.sin β := M12
    by_contra hn
    have : b * Real.sin (α + β) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) sγ.le
    have : 0 < c * Real.sin β := mul_pos hc0 sβ
    linarith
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

#print axioms tt2_dmat18_swap

end Erdos634.Draft.BeesonOther1206M
