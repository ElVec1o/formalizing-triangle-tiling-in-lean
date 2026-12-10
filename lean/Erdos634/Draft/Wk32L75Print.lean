import Mathlib
import Erdos634.Draft.BeesonL88D
import Erdos634.Draft.BeesonL87A
import Erdos634.Draft.Wk31L74Print

/-!
# Wk32: Beeson 1206.1974 v9, Lemma 7.5 (i) as printed (row I-L7.5)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v9, Lemma 7.5, Lemma 7.4, Corollary 7.3 and their proofs), Beeson-Rosu, Laczkovich, Zhang, Paliy.
Formalization debt, not progress on the /goal outcomes.

The Lean proof of Lemma 7.5 is NOT new: `BeesonL86.lemma75iStmt_proved` (BoundaryAnalogue discharged, `BeesonL86E`) proves it in the normal
position and for the irrational-angle branch (`IrrPi alpha`), and `BeesonL88.lemma75ii_proved` is clause (ii) in the same position.  The earlier
"NOT closed, needs BoundaryAnalogue B1-B4" of Wk31 was stale.  This file is the thin bridge to the PRINTED hypotheses:

* printed: ABC isosceles with base angles `beta` at A and C, N-tiled by a tile `(alpha, beta, pi/2)` with sides `(a, b, c)`,
  `beta not in {pi/6, pi/4, pi/3}`, `sqrt (N/2)` irrational;  Lean `Lemma75iStmt`: `c = 1`, vertex labelling fixed, `IrrPi alpha`.
* the bridge: `normal_form` (relabel + scale), and `IrrPi alpha` DERIVED from the printed hypotheses (`rational_alpha_irr`: a rational `alpha`
  with `N` not twice a square forces `alpha in {pi/4, pi/3, pi/6}`, so `beta in {pi/4, pi/6, pi/3}`).
* the printed "a/c and b/c" are `oppLen j / oppLen l` for the tile vertices `j` (angle `alpha`), `k` (angle `beta`), `l` (right angle).
-/

open scoped Classical

namespace Erdos634.Wk32

open Erdos634.Geometry Erdos634.EdgeWordConversion Erdos634.Draft.LaczFormal Erdos634.Draft.TheoremPConditional
  Erdos634.BeesonMap36

/-- `sqrt (N/2)` irrational iff `N` is not twice a square (the direction used here). -/
theorem not_twice_sq_of_irr {N : ℕ} (hirr : Irrational (Real.sqrt ((N : ℝ) / 2))) : ¬ ∃ k : ℕ, N = 2 * k ^ 2 := by
  rintro ⟨k, hk⟩
  apply hirr
  refine ⟨(k : ℚ), ?_⟩
  rw [hk]; push_cast
  rw [show (2 * (k : ℝ) ^ 2) / 2 = (k : ℝ) ^ 2 by ring, Real.sqrt_sq (by positivity)]

/-- The printed hypotheses force `alpha` irrational (as a multiple of `pi`). -/
theorem irrPi_alpha_of_print {N : ℕ} (D : CongruentDissection N) {α β : ℝ} (ht : TileAngles D α β (Real.pi / 2))
    (hg : TgtAngles D β β (2 * α)) (h6 : β ≠ Real.pi / 6) (h4 : β ≠ Real.pi / 4) (h3 : β ≠ Real.pi / 3)
    (hirr : Irrational (Real.sqrt ((N : ℝ) / 2))) (hβα : β = Real.pi / 2 - α) : IrrPi α := by
  rintro ⟨q, hq⟩
  rcases Erdos634.Draft.BeesonL87.rational_alpha_irr D ht hg ⟨q, hq⟩ (not_twice_sq_of_irr hirr) with h | h | h
  · apply h4; rw [hβα, h]; ring
  · apply h6; rw [hβα, h]; ring
  · apply h3; rw [hβα, h]; ring

/-- **Beeson 1206.1974 v9, Lemma 7.5 (i), as printed**: a real `CongruentDissection` (any `N`, reflections, any labelling) with tile angles
`(alpha, beta, pi/2)`, isosceles target with base angles `beta` (apex angle `2 alpha`), `beta not in {pi/6, pi/4, pi/3}`, `lambda = sqrt (N/2)`
irrational.  Then `a/c` and `b/c` are rational multiples of `lambda`, where `a, b, c` are the sides of the model tile opposite its vertices
`j, k, l` with angles `alpha, beta, pi/2`. -/
theorem l75_printed_i {N : ℕ} (D : CongruentDissection N) {α β : ℝ} (ht : TileAngles D α β (Real.pi / 2))
    (hg : TgtAngles D β β (2 * α)) (h6 : β ≠ Real.pi / 6) (h4 : β ≠ Real.pi / 4) (h3 : β ≠ Real.pi / 3)
    (hirr : Irrational (Real.sqrt ((N : ℝ) / 2))) :
    ∀ j k l : Fin 3, D.model.angleAt j = α → D.model.angleAt k = β → D.model.angleAt l = Real.pi / 2 →
      ∃ x z : ℚ, D.model.oppLen j / D.model.oppLen l = x * Real.sqrt ((N : ℝ) / 2) ∧
        D.model.oppLen k / D.model.oppLen l = z * Real.sqrt ((N : ℝ) / 2) := by
  intro j k l hj hk hl
  obtain ⟨D', hright, hc, hiso, hbase, m0, m1, m2, t0, t2, t1⟩ := normal_form D ht hg
  have hN0 : 0 < N := N_pos D
  have hα0 : 0 < α := by rw [← m2]; exact Erdos634.MarchFlank.cornerAngle_pos D'.model 2
  have hβ0 : 0 < β := by rw [← m0]; exact Erdos634.MarchFlank.cornerAngle_pos D'.model 0
  have hsum := D'.model.angleAt_sum
  rw [m0, m1, m2] at hsum
  have hpi := Real.pi_pos
  have hβα : β = Real.pi / 2 - α := by linarith
  have hIrr : IrrPi α := irrPi_alpha_of_print D ht hg h6 h4 h3 hirr hβα
  have hlam0 : 0 < Real.sqrt ((N : ℝ) / 2) := Real.sqrt_pos.mpr (by positivity)
  have hlam : 2 * Real.sqrt ((N : ℝ) / 2) ^ 2 = N := by
    rw [Real.sq_sqrt (by positivity)]; ring
  obtain ⟨x, z, hx, hz⟩ := Erdos634.Draft.BeesonL86.lemma75iStmt_proved D' hirr hlam0 hlam hright hc hiso hbase m1
    (by rw [m2]; exact hIrr)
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
  refine ⟨x, z, ?_, ?_⟩
  · have e1 := Erdos634.Geometry.A1Field.oppLen_eq D.model j
    have e2 := Erdos634.Geometry.A1Field.oppLen_eq D.model l
    rw [hj] at e1; rw [hl, Real.sin_pi_div_two] at e2
    have hcd : 0 < Erdos634.Geometry.A1Field.circD D.model := by
      have := D.model.oppLen_pos 0
      have e0 := Erdos634.Geometry.A1Field.oppLen_eq D.model 0
      have hs := Erdos634.Geometry.A1Field.sin_angle_pos D.model 0
      rw [e0] at this
      exact pos_of_mul_pos_left this hs.le
    rw [e1, e2, mul_one, mul_div_cancel_left₀ _ hcd.ne', ← ha, hx]
  · have e1 := Erdos634.Geometry.A1Field.oppLen_eq D.model k
    have e2 := Erdos634.Geometry.A1Field.oppLen_eq D.model l
    rw [hk, hβα, Real.sin_pi_div_two_sub] at e1
    rw [hl, Real.sin_pi_div_two] at e2
    have hcd : 0 < Erdos634.Geometry.A1Field.circD D.model := by
      have := D.model.oppLen_pos 0
      have e0 := Erdos634.Geometry.A1Field.oppLen_eq D.model 0
      have hs := Erdos634.Geometry.A1Field.sin_angle_pos D.model 0
      rw [e0] at this
      exact pos_of_mul_pos_left this hs.le
    rw [e1, e2, mul_one, mul_div_cancel_left₀ _ hcd.ne', ← hb, hz]

end Erdos634.Wk32

#print axioms Erdos634.Wk32.irrPi_alpha_of_print
#print axioms Erdos634.Wk32.l75_printed_i
