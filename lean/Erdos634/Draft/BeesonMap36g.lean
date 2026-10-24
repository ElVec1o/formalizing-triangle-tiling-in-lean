import Mathlib
import Erdos634.Draft.BeesonMap36f
import Erdos634.Draft.BeesonFan3L74Wit

/-!
# Beeson Theorem 7.8: a real witness for the hypotheses of `thm78_real` (batch 36g)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Thm 7.8), Beeson-Rosu.  Formalization debt, not progress on the /goal.

The 4-tile midpoint subdivision `BeesonFan2.witD` (tile `(0,0),(1/2,1/2),(1,0)`, target `(0,0),(1,1),(2,0)`) has: tile angles
`(pi/4, pi/4, pi/2)`, an isosceles non-equilateral target, `N = 4`: every hypothesis of `thm78_real` holds, and the conclusion is the
shape (i) (`N` a square; here also `alpha = beta = pi/4`, the printed (i)).  Only the rational-angle branch has a real witness;
there is no real dissection in the corpus for the irrational branch (`N` an even sum of two squares which is not twice a square).
-/

open scoped Classical

namespace Erdos634.BeesonMap36

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.LaczFormal Erdos634.Draft.TheoremPConditional Erdos634.BeesonFan2
  Erdos634.BeesonMap24c Erdos634.Draft.G3CAng Erdos634.Subdivision

set_option maxHeartbeats 1600000 in
theorem wit_thm78 :
    ∃ (N : ℕ) (D : CongruentDissection N), (∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j) ∧
      ¬ Equilateral D ∧ TileAngles D (Real.pi / 4) (Real.pi / 4) (Real.pi / 2) ∧ Thm78Conc N := by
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
  -- model angles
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
  -- target angles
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
  have hne : ¬ Equilateral (N := 2 * 2) witD := by
    intro h
    have h1 := h 1
    rw [ta1] at h1
    linarith
  have hiso : ∃ i j : Fin 3, i ≠ j ∧ witD.target.angleAt i = witD.target.angleAt j :=
    ⟨0, 2, by decide, by rw [ta0, ta2]⟩
  have htile : TileAngles (N := 2 * 2) witD (Real.pi / 4) (Real.pi / 4) (Real.pi / 2) := by
    refine ⟨Equiv.swap 1 2, ?_, ?_, ?_⟩
    · rw [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide, ma0]
    · rw [show (Equiv.swap (1 : Fin 3) 2) 1 = 2 by decide, ma2]
    · rw [show (Equiv.swap (1 : Fin 3) 2) 2 = 1 by decide, ma1]
  exact ⟨2 * 2, witD, hiso, hne, htile, Or.inl ⟨2, by norm_num⟩⟩

#print axioms Erdos634.BeesonMap36.wit_thm78

end Erdos634.BeesonMap36
