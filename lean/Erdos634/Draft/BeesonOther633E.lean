import Mathlib
import Erdos634.Draft.BeesonOther633A
import Erdos634.Draft.LaczFormalL35Print
import Erdos634.Draft.A1FieldClause
import Erdos634.ARAGeom

/-!
# Beeson-Laczkovich-Zhang, "Solution of Erdos Problem 633" (arXiv 2604.03609 v3): Prop 31 existence half and the area bridge

SUPERSEDED (2026-10-26, audit gap G8): Prop 31 (2) is unconditional as `B633NC.prop31_unc` (no `hm`); the conditional statement below is kept unchanged.

NOTE, UNAUDITED.  Credit: Beeson, Laczkovich, Zhang (2604.03609, Prop 31 and Prop 10), Laczkovich (DM 140 (1995), Thm 2.5; the Lean statement
is `LaczL35.thm25_printed`), Beeson-Zhang, Beeson-Rosu, Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.

* `prop31_exists`: **Prop 31 (1)**.  `0 < alpha < pi/3`, `sqrt 3 tan(alpha/2)` rational (the paper's `sqrt 3 tan(A/4)` with `A = 2 alpha`),
  `beta = pi/3 - alpha`: every triangle `T` with angles `(2 alpha, 2 beta, pi/3)` is a union of finitely many congruent triangles with
  angles `(alpha, beta, 2 pi/3)` (a real `CongruentDissection M`).  Derived from `LaczL35.thm25_printed` (fifth shape) and `prop10_cond_iff`.
* `hh_circ`, `tile_count_formula`: the area bridge.  For any `CongruentDissection N` with model angles `(alpha, beta, 2pi/3)` and target angles
  `(2 alpha, 2 beta, pi/3)` (vertex labelling fixed), `N = 4 cos(alpha) cos(beta) * (circD target / circD model)^2`, where `circD` is the
  circumdiameter.  This replaces the HYPOTHESIS `hN` of `BeesonOther633A.prop31_not_square` (`N = 4 cos cos m^2`) by an identity, leaving
  only the rationality of `m = circD target / circD model` (the paper's integer rescaling of the sides).
* `prop31_not_square_dissection`: Prop 31 (2) for a real dissection, given `m in Q`.
* NOT proved: that `m` is rational for an arbitrary dissection.  It needs "each side of the target is a sum of tile edges" (boundary edge
  decomposition) with the commensurability of the tile (Prop 10); no such lemma is in the Lean corpus.  So Prop 31 (2) for every real dissection
  stays conditional on `hm`.  Control: the 143 tiling of (39,49,55) by (3,5,7): `m = 7` (`control143_ratio`).
-/

open Real Erdos634.Geometry

namespace Erdos634.Draft.BeesonOther633E

open Erdos634.Draft.BeesonOther633A Erdos634.Geometry.A1Field Erdos634.LaczL35

/-- **Prop 31 (1)**: existence of the tiling (Laczkovich DM 140 Thm 2.5, fifth shape). -/
theorem prop31_exists {α β : ℝ} (h0 : 0 < α) (h1 : α < π / 3) (hr : Cond2 α) (hβ : β = π / 3 - α) (T : Tri)
    (hT : HasAngles T (2 * α) (2 * β) (α + β)) :
    PrintedConcl T α β (2 * π / 3) := by
  have hpi := pi_pos
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := (prop10_cond_iff h0 (by linarith)).2 hr
  exact thm25_printed α β (2 * π / 3) h0 h1 ⟨p, hp.symm⟩ ⟨q, hq.symm⟩ hβ rfl T
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hT)))))

/-- Heron form via the circumdiameter: `Hh(a,b,c) = 4 D^4 (sin A sin B sin C)^2`. -/
theorem hh_circ (T : Tri) :
    Erdos634.ARA.Hh (T.oppLen 0) (T.oppLen 1) (T.oppLen 2)
      = 4 * circD T ^ 4 * (sin (T.angleAt 0) * sin (T.angleAt 1) * sin (T.angleAt 2)) ^ 2 := by
  have e0 := oppLen_eq T 0
  have e1 := oppLen_eq T 1
  have e2 := oppLen_eq T 2
  have hs := T.angleAt_sum
  have hC : T.angleAt 2 = π - (T.angleAt 0 + T.angleAt 1) := by linarith
  have hsC : sin (T.angleAt 2) = sin (T.angleAt 0) * cos (T.angleAt 1) + cos (T.angleAt 0) * sin (T.angleAt 1) := by
    rw [hC, Real.sin_pi_sub, Real.sin_add]
  rw [e0, e1, e2, hsC]
  have hA := Real.sin_sq_add_cos_sq (T.angleAt 0)
  have hB := Real.sin_sq_add_cos_sq (T.angleAt 1)
  unfold Erdos634.ARA.Hh
  generalize sin (T.angleAt 0) = sA at *
  generalize sin (T.angleAt 1) = sB at *
  generalize cos (T.angleAt 0) = cA at *
  generalize cos (T.angleAt 1) = cB at *
  generalize circD T = D at *
  linear_combination (D ^ 4 * (-cA ^ 2 * sB ^ 4 - 4 * cA * cB * sA * sB ^ 3 - 6 * cB ^ 2 * sA ^ 2 * sB ^ 2
      - 3 * sA ^ 2 * sB ^ 4 + 2 * sA ^ 2 * sB ^ 2 + sB ^ 4)) * hA
    + (D ^ 4 * (-4 * cA * cB * sA ^ 3 * sB - cB ^ 2 * sA ^ 4 + 3 * sA ^ 4 * sB ^ 2 + sA ^ 4 - 4 * sA ^ 2 * sB ^ 2)) * hB

/-- **Area bridge** for the Prop 31 shapes: `N = 4 cos alpha cos beta (D_T / D_t)^2`. -/
theorem tile_count_formula {N : ℕ} (D : CongruentDissection N) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β = π / 3)
    (m0 : D.model.angleAt 0 = α) (m1 : D.model.angleAt 1 = β) (m2 : D.model.angleAt 2 = 2 * π / 3)
    (t0 : D.target.angleAt 0 = 2 * α) (t1 : D.target.angleAt 1 = 2 * β) (t2 : D.target.angleAt 2 = π / 3) :
    (N : ℝ) = 4 * cos α * cos β * (circD D.target / circD D.model) ^ 2 := by
  have hpi := pi_pos
  have h := Erdos634.ARA.area_heron D
  rw [hh_circ, hh_circ, m0, m1, m2, t0, t1, t2] at h
  have hDm := circD_pos D.model
  have hDt := circD_pos D.target
  have hsα : 0 < sin α := sin_pos_of_pos_of_lt_pi hα (by linarith)
  have hsβ : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ (by linarith)
  have hs3 : sin (2 * π / 3) = sin (π / 3) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub]
  have hs3p : 0 < sin (π / 3) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [hs3] at h
  have hcα : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcβ : 0 < cos β := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [sin_two_mul α, sin_two_mul β] at h
  set P := sin α * sin β * sin (π / 3) with hP
  have hPpos : 0 < P := by positivity
  have h2 : ((N : ℝ) * circD D.model ^ 2 * P) ^ 2
      = (circD D.target ^ 2 * (4 * cos α * cos β * P)) ^ 2 := by
    rw [hP] at *
    nlinarith [h]
  have h3 : (N : ℝ) * circD D.model ^ 2 * P = circD D.target ^ 2 * (4 * cos α * cos β * P) := by
    have a1 : 0 ≤ (N : ℝ) * circD D.model ^ 2 * P := by positivity
    have a2 : 0 ≤ circD D.target ^ 2 * (4 * cos α * cos β * P) := by positivity
    exact (sq_eq_sq₀ a1 a2).1 h2
  rw [div_pow]
  field_simp
  have := mul_right_cancel₀ hPpos.ne' (by linarith [h3] : (N : ℝ) * circD D.model ^ 2 * P
    = (circD D.target ^ 2 * (4 * cos α * cos β)) * P)
  linarith

/-- **Prop 31 (2) for a real dissection**, given the rescaling `m = D_T / D_t in Q`. -/
theorem prop31_not_square_dissection {N : ℕ} (D : CongruentDissection N) {α : ℝ} (hα : 0 < α) (h1 : α < π / 3)
    (hr : Cond2 α)
    (m0 : D.model.angleAt 0 = α) (m1 : D.model.angleAt 1 = π / 3 - α) (m2 : D.model.angleAt 2 = 2 * π / 3)
    (t0 : D.target.angleAt 0 = 2 * α) (t1 : D.target.angleAt 1 = 2 * (π / 3 - α)) (t2 : D.target.angleAt 2 = π / 3)
    (hm : ∃ m : ℚ, ((m : ℚ) : ℝ) = circD D.target / circD D.model) : ¬ IsSquare N := by
  have hpi := pi_pos
  have hf := tile_count_formula D hα (by linarith : 0 < π / 3 - α) (by ring) m0 m1 m2 t0 t1 t2
  obtain ⟨m, hm⟩ := hm
  rw [← hm] at hf
  have hcα : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcβ : 0 < cos (π / 3 - α) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hDm := circD_pos D.model
  have hDt := circD_pos D.target
  have hmpos : (0 : ℝ) < (m : ℝ) := by rw [hm]; positivity
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := by rw [hf]; positivity
    exact_mod_cast this
  exact prop31_not_square hα h1 hr N hNpos m (by rw [hf])

/-- Control: the 143 tiling (tile (3,5,7), `cos alpha = 13/14`, `cos beta = 11/14`, target (39,49,55)): `m = 7`. -/
theorem control143_ratio : (143 : ℚ) = 4 * (13 / 14) * (11 / 14) * 7 ^ 2 := by norm_num

#print axioms Erdos634.Draft.BeesonOther633E.prop31_exists
#print axioms Erdos634.Draft.BeesonOther633E.hh_circ
#print axioms Erdos634.Draft.BeesonOther633E.tile_count_formula
#print axioms Erdos634.Draft.BeesonOther633E.prop31_not_square_dissection

end Erdos634.Draft.BeesonOther633E
