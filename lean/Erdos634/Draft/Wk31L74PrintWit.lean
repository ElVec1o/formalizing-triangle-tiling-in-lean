import Mathlib
import Erdos634.Draft.Wk31L74Print

/-!
# Wk31: a real witness for every hypothesis of `Wk31.l74_printed` (Beeson 1206.1974 v9, Lemma 7.4)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v9, Lemma 7.4), Beeson-Rosu, Zhang, Laczkovich, Paliy.
The 4-tile midpoint subdivision `BeesonFan2.witD` of the right isosceles triangle (`N = 2*2`): tile angles `(pi/4, pi/4, pi/2)`,
isosceles target with base angles `pi/4` and apex `pi/2`, `beta = pi/4 != pi/6`, and `sqrt (N/2) = sqrt 2` irrational.
(The tile-angle and target-angle facts are re-derived here with `N = 2*2` pinned; `BeesonMap36h.wit_branch_angles` only has `N` existential.)
-/

open scoped Classical

namespace Erdos634.Wk31

open Erdos634.Geometry Erdos634.CertCoord Erdos634.EdgeWordConversion Erdos634.Draft.LaczFormal Erdos634.Draft.TheoremPConditional
  Erdos634.BeesonFan3 Erdos634.BeesonFan2 Erdos634.BeesonMap24c Erdos634.Draft.G3CAng Erdos634.Subdivision IntermediateField
  Erdos634.BeesonMap36

set_option maxHeartbeats 1600000 in
theorem witD_angles :
    TileAngles (N := 2 * 2) witD (Real.pi / 4) (Real.pi / 4) (Real.pi / 2) ∧
      TgtAngles (N := 2 * 2) witD (Real.pi / 4) (Real.pi / 4) (2 * (Real.pi / 4)) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hpi := Real.pi_pos
  have hT0 : witD.target.pts 0 = mkPt 0 0 := rfl
  have hT1 : witD.target.pts 1 = mkPt 1 1 := by
    show P (mkPt 0 0) (mkPt (1 / 2) (1 / 2)) (mkPt 1 0) 2 0 = mkPt 1 1
    ext i; fin_cases i <;> simp [P] <;> norm_num
  have hT2 : witD.target.pts 2 = mkPt 2 0 := by
    show P (mkPt 0 0) (mkPt (1 / 2) (1 / 2)) (mkPt 1 0) 0 2 = mkPt 2 0
    ext i; fin_cases i <;> simp [P] <;> norm_num
  have hM0 : witD.model.pts 0 = mkPt 0 0 := rfl
  have hM1 : witD.model.pts 1 = mkPt (1 / 2) (1 / 2) := rfl
  have hM2 : witD.model.pts 2 = mkPt 1 0 := rfl
  have d : ∀ (p q : Plane) (r : ℝ), 0 ≤ r → dist p q ^ 2 = r ^ 2 → dist p q = r :=
    fun p q r hr h => Erdos634.Draft.FluxWitness.dist_of_sq' hr h
  have mo0 : witD.model.oppLen 0 = Real.sqrt 2 / 2 := by
    show dist (witD.model.pts 1) (witD.model.pts 2) = _
    rw [hM1, hM2]; exact d _ _ _ (by positivity) (by rw [dist_sq_mkPt]; nlinarith)
  have mo1 : witD.model.oppLen 1 = 1 := by
    show dist (witD.model.pts 2) (witD.model.pts 0) = _
    rw [hM2, hM0]; exact d _ _ _ (by norm_num) (by rw [dist_sq_mkPt]; norm_num)
  have mo2 : witD.model.oppLen 2 = Real.sqrt 2 / 2 := by
    show dist (witD.model.pts 0) (witD.model.pts 1) = _
    rw [hM0, hM1]; exact d _ _ _ (by positivity) (by rw [dist_sq_mkPt]; nlinarith)
  have to0 : witD.target.oppLen 0 = Real.sqrt 2 := by
    show dist (witD.target.pts 1) (witD.target.pts 2) = _
    rw [hT1, hT2]; exact d _ _ _ hs0.le (by rw [dist_sq_mkPt]; norm_num)
  have to1 : witD.target.oppLen 1 = 2 := by
    show dist (witD.target.pts 2) (witD.target.pts 0) = _
    rw [hT2, hT0]; exact d _ _ _ (by norm_num) (by rw [dist_sq_mkPt]; norm_num)
  have to2 : witD.target.oppLen 2 = Real.sqrt 2 := by
    show dist (witD.target.pts 0) (witD.target.pts 1) = _
    rw [hT0, hT1]; exact d _ _ _ hs0.le (by rw [dist_sq_mkPt]; norm_num)
  have cpi4 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hcpi2 : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  have inj : ∀ {x y : ℝ}, 0 ≤ x → x ≤ Real.pi → 0 ≤ y → y ≤ Real.pi → Real.cos x = Real.cos y → x = y :=
    fun hx1 hx2 hy1 hy2 h => Real.injOn_cos ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ h
  have ang := fun (T : Erdos634.Geometry.Tri) (k : Fin 3) => Erdos634.Draft.FluxPaperWitness.cornerAngle_mem' (T.pts (k + 1)) (T.pts k) (T.pts (k + 2))
  have mc1 : Real.cos (witD.model.angleAt 1) = 0 := by
    rw [cos_angleAt_opp witD.model 1 (by show 0 < witD.model.oppLen 2; rw [mo2]; positivity)
      (by show 0 < witD.model.oppLen 0; rw [mo0]; positivity)]
    show (witD.model.oppLen 2 ^ 2 + witD.model.oppLen 0 ^ 2 - witD.model.oppLen 1 ^ 2) / _ = 0
    rw [mo0, mo1, mo2, div_eq_zero_iff]; left; nlinarith [hs]
  have ma1 : witD.model.angleAt 1 = Real.pi / 2 :=
    inj (ang _ _).1 (ang _ _).2 (by positivity) (by linarith) (mc1.trans hcpi2.symm)
  have mc0 : Real.cos (witD.model.angleAt 0) = Real.sqrt 2 / 2 := by
    rw [cos_angleAt_opp witD.model 0 (by show 0 < witD.model.oppLen 1; rw [mo1]; norm_num)
      (by show 0 < witD.model.oppLen 2; rw [mo2]; positivity)]
    show (witD.model.oppLen 1 ^ 2 + witD.model.oppLen 2 ^ 2 - witD.model.oppLen 0 ^ 2) / (2 * witD.model.oppLen 1 * witD.model.oppLen 2) = _
    rw [mo0, mo1, mo2, div_eq_iff (by positivity)]
    nlinarith [hs]
  have ma0 : witD.model.angleAt 0 = Real.pi / 4 :=
    inj (ang _ _).1 (ang _ _).2 (by positivity) (by linarith) (mc0.trans cpi4.symm)
  have ma2 : witD.model.angleAt 2 = Real.pi / 4 := by
    have := witD.model.angleAt_sum; rw [ma0, ma1] at this; linarith
  have tc1 : Real.cos (witD.target.angleAt 1) = 0 := by
    rw [cos_angleAt_opp witD.target 1 (by show 0 < witD.target.oppLen 2; rw [to2]; positivity)
      (by show 0 < witD.target.oppLen 0; rw [to0]; positivity)]
    show (witD.target.oppLen 2 ^ 2 + witD.target.oppLen 0 ^ 2 - witD.target.oppLen 1 ^ 2) / _ = 0
    rw [to0, to1, to2, div_eq_zero_iff]; left; nlinarith [hs]
  have ta1 : witD.target.angleAt 1 = Real.pi / 2 :=
    inj (ang _ _).1 (ang _ _).2 (by positivity) (by linarith) (tc1.trans hcpi2.symm)
  have tc0 : Real.cos (witD.target.angleAt 0) = Real.sqrt 2 / 2 := by
    rw [cos_angleAt_opp witD.target 0 (by show 0 < witD.target.oppLen 1; rw [to1]; norm_num)
      (by show 0 < witD.target.oppLen 2; rw [to2]; positivity)]
    show (witD.target.oppLen 1 ^ 2 + witD.target.oppLen 2 ^ 2 - witD.target.oppLen 0 ^ 2) / (2 * witD.target.oppLen 1 * witD.target.oppLen 2) = _
    rw [to0, to1, to2, div_eq_iff (by positivity)]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [show Real.sqrt 2 / 2 * (2 * 2 * Real.sqrt 2) = 2 * (Real.sqrt 2 * Real.sqrt 2) by ring, h2]
    ring
  have ta0 : witD.target.angleAt 0 = Real.pi / 4 :=
    inj (ang _ _).1 (ang _ _).2 (by positivity) (by linarith) (tc0.trans cpi4.symm)
  have ta2 : witD.target.angleAt 2 = Real.pi / 4 := by
    have := witD.target.angleAt_sum; rw [ta0, ta1] at this; linarith
  refine ⟨?_, ?_⟩
  · refine ⟨Equiv.swap 1 2, ?_, ?_, ?_⟩
    · rw [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide, ma0]
    · rw [show (Equiv.swap (1 : Fin 3) 2) 1 = 2 by decide, ma2]
    · rw [show (Equiv.swap (1 : Fin 3) 2) 2 = 1 by decide, ma1]
  · refine ⟨Equiv.swap 1 2, ?_, ?_, ?_⟩
    · rw [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide, ta0]
    · rw [show (Equiv.swap (1 : Fin 3) 2) 1 = 2 by decide, ta2]
    · rw [show (Equiv.swap (1 : Fin 3) 2) 2 = 1 by decide, ta1]; ring

/-- every hypothesis of `l74_printed` holds on the 4-tile dissection, and the conclusion holds there (`a = b = sqrt 2 / 2`). -/
theorem l74_printed_witness :
    ∃ D : CongruentDissection (2 * 2), ∃ α β : ℝ, TileAngles D α β (Real.pi / 2) ∧ TgtAngles D β β (2 * α) ∧
      β ≠ Real.pi / 6 ∧ Irrational (Real.sqrt (((2 * 2 : ℕ) : ℝ) / 2)) ∧
      Real.sin α ∈ adjoin ℚ {Real.sqrt (((2 * 2 : ℕ) : ℝ) / 2)} ∧ Real.cos α ∈ adjoin ℚ {Real.sqrt (((2 * 2 : ℕ) : ℝ) / 2)} := by
  obtain ⟨h1, h2⟩ := witD_angles
  have hpi := Real.pi_pos
  have hirr : Irrational (Real.sqrt (((2 * 2 : ℕ) : ℝ) / 2)) := by
    have : (((2 * 2 : ℕ) : ℝ) / 2) = 2 := by push_cast; norm_num
    rw [this]; exact irrational_sqrt_two
  have hne : Real.pi / 4 ≠ Real.pi / 6 := by intro h; linarith
  exact ⟨witD, _, _, h1, h2, hne, hirr, l74_printed witD h1 h2 hne hirr⟩

end Erdos634.Wk31

#print axioms Erdos634.Wk31.witD_angles
#print axioms Erdos634.Wk31.l74_printed_witness
