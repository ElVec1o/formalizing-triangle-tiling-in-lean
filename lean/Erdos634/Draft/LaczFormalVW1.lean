-- Draft/LaczFormalVW1.lean -- WITNESSES (non-vacuity) for Laczkovich DCG 48 (2012) Lemma 3.2, Lemma 3.8 (both branches), Thm 3.6 / Cor 3.7, rational q /= 1.
--   W2  `vw_lemma32_PT`      : `RG.lemma32_tiling` instantiated on the 6-tile IRREGULAR tiling `Combi5.PT` (every hypothesis proved, `Hyg2.irregularIdx_PT`, `Combi5.hidxA`).
--   W4a `vw_lem38_regular`   : `Combi4.lem38_regular` instantiated on the REGULAR tiling `rTilingSqrt3` (hypotheses hang, hgamma, RegularPQ all proved).
--   W3  `vw_thm36_PT`        : `L3xxB.thm36_iff` (both directions) on the irregular tiling `PT.C` (rectangle [0,3] x sqrt 3, tile 30-60-90).
--       `vw_cor37_square`    : `L3xxB.cor37_iff` on the unit square, right isosceles tile.
--   W5  `vw_thm36_q2`        : rational q /= 1: rectangle 2 x sqrt 3, ratio sin(pi/3)/sin(pi/6) = sqrt 3 = 2 * (sqrt 3 / 2) (q = 2); the dissection is produced by
--                              `thm36_iff.mpr` (via `thm36_if`) and `L2B7F.lemma38` is applied to it.
-- NOT witnessed here: FluxGRow3Witness (isosceles TRIANGLE target, not a pgramSet) cannot instantiate `lemma38` or `thm36_iff` (their hypothesis is region = pgramSet O u w);
-- it instantiates only `lemma32_tri` (`RG4.witness_lemma32_irr`, already in LaczFormal32e4).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012) Lemma 3.2, 3.8, Thm 3.6, Cor 3.7), Beeson-Zhang.
import Erdos634.Draft.LaczFormalHyg2a
import Erdos634.Draft.LaczFormal3xxB
import Erdos634.Draft.LaczFormalCombi6
import Erdos634.Draft.LaczFormalThm21AssemblyWit

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.CertCoord
  Erdos634.Draft.LaczFormal.RG Erdos634.Laczkovich.L2B7A

namespace Erdos634.Laczkovich.VW1

/-! ### W2: Lemma 3.2 on the irregular 6-tile tiling -/

theorem vw_lemma32_PT :
    ∀ l : Fin 3, angleAt Combi5.PT.C.model l ∈ Submodule.span ℚ (Set.range Combi5.PT.P.angle) :=
  lemma32_tiling Combi5.PT Combi5.sg Combi5.hidxA Hyg2.irregularIdx_PT

/-! ### W4a: Lemma 3.8, regular branch -/

theorem rect_angle (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (i : Fin 4) : (rectPoly p q hp hq).angle i = Real.pi / 2 := by
  fin_cases i
  · show EuclideanGeometry.angle (mkPt 0 q) (mkPt 0 0) (mkPt p 0) = Real.pi / 2
    unfold EuclideanGeometry.angle
    rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    simp [PiLp.inner_apply, Fin.sum_univ_two, mkPt]
  · show EuclideanGeometry.angle (mkPt 0 0) (mkPt p 0) (mkPt p q) = Real.pi / 2
    unfold EuclideanGeometry.angle
    rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    simp [PiLp.inner_apply, Fin.sum_univ_two, mkPt]
  · show EuclideanGeometry.angle (mkPt p 0) (mkPt p q) (mkPt 0 q) = Real.pi / 2
    unfold EuclideanGeometry.angle
    rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    simp [PiLp.inner_apply, Fin.sum_univ_two, mkPt]
  · show EuclideanGeometry.angle (mkPt p q) (mkPt 0 q) (mkPt 0 0) = Real.pi / 2
    unfold EuclideanGeometry.angle
    rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    simp [PiLp.inner_apply, Fin.sum_univ_two, mkPt]

theorem vw_lem38_regular :
    (∃ q : ℚ, rTilingSqrt3.P.side 0 / rTilingSqrt3.P.side 3 =
        q * (sideOpp rTilingSqrt3.C.model 0 / sideOpp rTilingSqrt3.C.model 1)) ∨
    (∃ q : ℚ, rTilingSqrt3.P.side 3 / rTilingSqrt3.P.side 0 =
        q * (sideOpp rTilingSqrt3.C.model 0 / sideOpp rTilingSqrt3.C.model 1)) :=
  Erdos634.Laczkovich.Combi4.lem38_regular rTilingSqrt3
    (fun i => rect_angle 1 _ one_pos (Real.sqrt_pos.mpr (by norm_num)) i)
    (rDiss_gamma one_pos (Real.sqrt_pos.mpr (by norm_num)))
    (rDiss_regular one_pos (Real.sqrt_pos.mpr (by norm_num)))

/-! ### W3: Theorem 3.6 on the irregular tiling `PT.C` -/

theorem model_angle1 : angleAt Combi5.PT.C.model 1 = Real.pi / 6 := by
  have h := Erdos634.Draft.LaczFormal.angleAt_sum Combi5.PT.C.model
  have h0 := Hyg2.model_angle0
  have h2 : angleAt Combi5.PT.C.model 2 = Real.pi / 2 := Combi5.hγ
  have : angleAt Combi5.PT.C.model 0 + angleAt Combi5.PT.C.model 1 + angleAt Combi5.PT.C.model 2 = Real.pi := h
  linarith

theorem vw_thm36_PT :
    ∃ (O u w : Plane) (hu : u ≠ 0) (hw : w ≠ 0) (hperp : u 0 * w 0 + u 1 * w 1 = 0),
      Combi5.PT.C.region = pgramSet O u w ∧ IrregularIdx Combi5.PT.C Combi5.sg ∧
      L3xxB.Cond ![Real.pi / 3, Real.pi / 6, Real.pi / 2] (‖w‖ / ‖u‖) ∧
      (L3xxB.Cond ![Real.pi / 3, Real.pi / 6, Real.pi / 2] (‖w‖ / ‖u‖) →
        ∃ (N : ℕ) (C : CongruentRegionDissection N), C.region = pgramSet O u w ∧
          ∃ σ : Equiv.Perm (Fin 3), ∀ t, angleAt C.model (σ t) = ![Real.pi / 3, Real.pi / 6, Real.pi / 2] t) := by
  obtain ⟨hu, hw⟩ := Erdos634.Draft.LaczFormal.RG.l2b7_ne Combi5.PT
  have hperp := Erdos634.Draft.LaczFormal.RG.l2b7_perp Combi5.PT (Combi5.hang 0)
  have hreg : Combi5.PT.C.region =
      pgramSet (Combi5.rectP.v 0) (Combi5.rectP.v 1 - Combi5.rectP.v 0) (Combi5.rectP.v 3 - Combi5.rectP.v 0) := by
    rw [Combi5.PT.region_eq]; exact poly4_carrier Combi5.PT.P Hyg2.rectP_hpg
  have hpi := Real.pi_pos
  have key := @L3xxB.thm36_iff (Combi5.rectP.v 0) _ _ hu hw hperp (Real.pi / 3) (Real.pi / 6) (Real.pi / 2)
    (by positivity) (by positivity) (by positivity) (by ring)
  have hdiss : ∃ (N : ℕ) (C : CongruentRegionDissection N),
      C.region = pgramSet (Combi5.rectP.v 0) (Combi5.rectP.v 1 - Combi5.rectP.v 0) (Combi5.rectP.v 3 - Combi5.rectP.v 0) ∧
        ∃ σ : Equiv.Perm (Fin 3), ∀ t, angleAt C.model (σ t) = ![Real.pi / 3, Real.pi / 6, Real.pi / 2] t := by
    refine ⟨6, Combi5.PT.C, hreg, 1, fun t => ?_⟩
    fin_cases t
    · exact Hyg2.model_angle0
    · exact model_angle1
    · exact Combi5.hγ
  exact ⟨_, _, _, hu, hw, hperp, hreg, Hyg2.irregularIdx_PT, key.mp hdiss, key.mpr⟩

/-! ### Cor 3.7 on the unit square -/

theorem sq_nonzero : (mkPt 1 0 : Plane) ≠ 0 ∧ (mkPt 0 1 : Plane) ≠ 0 := by
  constructor
  · intro h; have := congrArg (fun x : Plane => x 0) h; simp at this
  · intro h; have := congrArg (fun x : Plane => x 1) h; simp at this

theorem vw_cor37_square :
    ∃ (hu : (mkPt 1 0 : Plane) ≠ 0) (hw : (mkPt 0 1 : Plane) ≠ 0)
      (hperp : (mkPt 1 0 : Plane) 0 * (mkPt 0 1 : Plane) 0 + (mkPt 1 0 : Plane) 1 * (mkPt 0 1 : Plane) 1 = 0)
      (hsq : ‖(mkPt 1 0 : Plane)‖ = ‖(mkPt 0 1 : Plane)‖),
      (∃ (N : ℕ) (C : CongruentRegionDissection N), C.region = pgramSet 0 (mkPt 1 0) (mkPt 0 1) ∧
        ∃ σ : Equiv.Perm (Fin 3), ∀ t, angleAt C.model (σ t) = ![Real.pi / 4, Real.pi / 4, Real.pi / 2] t) ∧
      (∃ i k j : Fin 3, i ≠ k ∧ i ≠ j ∧ k ≠ j ∧ (![Real.pi / 4, Real.pi / 4, Real.pi / 2] : Fin 3 → ℝ) j = Real.pi / 2 ∧
        ∃ q : ℚ, Real.sin ((![Real.pi / 4, Real.pi / 4, Real.pi / 2] : Fin 3 → ℝ) i) /
          Real.sin ((![Real.pi / 4, Real.pi / 4, Real.pi / 2] : Fin 3 → ℝ) k) = q) := by
  obtain ⟨hu, hw⟩ := sq_nonzero
  have hperp : (mkPt 1 0 : Plane) 0 * (mkPt 0 1 : Plane) 0 + (mkPt 1 0 : Plane) 1 * (mkPt 0 1 : Plane) 1 = 0 := by simp
  have hsq : ‖(mkPt 1 0 : Plane)‖ = ‖(mkPt 0 1 : Plane)‖ := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, mkPt]
  have hpi := Real.pi_pos
  obtain ⟨C, hreg, h1, h0⟩ := Erdos634.Laczkovich.L2B6N.witness_square
  have hdiss : ∃ (N : ℕ) (C : CongruentRegionDissection N), C.region = pgramSet 0 (mkPt 1 0) (mkPt 0 1) ∧
        ∃ σ : Equiv.Perm (Fin 3), ∀ t, angleAt C.model (σ t) = ![Real.pi / 4, Real.pi / 4, Real.pi / 2] t := by
    refine ⟨2, C, by rw [hreg, Erdos634.Laczkovich.L1990Z.Rect_eq_pgram 1 1 one_pos one_pos], Equiv.swap 1 2, fun t => ?_⟩
    have hs : angleAt C.model 0 + angleAt C.model 1 + angleAt C.model 2 = Real.pi :=
      Erdos634.Draft.LaczFormal.angleAt_sum C.model
    fin_cases t
    · show angleAt C.model (Equiv.swap (1 : Fin 3) 2 0) = _
      rw [show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide]; exact h0
    · show angleAt C.model (Equiv.swap (1 : Fin 3) 2 1) = _
      rw [show Equiv.swap (1 : Fin 3) 2 1 = 2 by decide]; show _ = Real.pi / 4; linarith
    · show angleAt C.model (Equiv.swap (1 : Fin 3) 2 2) = _
      rw [show Equiv.swap (1 : Fin 3) 2 2 = 1 by decide]; exact h1
  exact ⟨hu, hw, hperp, hsq, hdiss,
    (L3xxB.cor37_iff hu hw hperp hsq _ _ _ (by positivity) (by positivity) (by positivity) (by ring)).mp hdiss⟩

/-! ### W5: rational q /= 1 (rectangle 2 x sqrt 3, 30-60-90 tile) -/

theorem norm_two0 : ‖(mkPt 2 0 : Plane)‖ = 2 := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, mkPt]

theorem norm_0s3 : ‖(mkPt 0 (Real.sqrt 3) : Plane)‖ = Real.sqrt 3 := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, mkPt]

theorem vw_thm36_q2 :
    ∃ (hu : (mkPt 2 0 : Plane) ≠ 0) (hw : (mkPt 0 (Real.sqrt 3) : Plane) ≠ 0),
      (∃ q : ℚ, q ≠ 1 ∧ Real.sin (Real.pi / 3) / Real.sin (Real.pi / 6) =
          q * (‖(mkPt 0 (Real.sqrt 3) : Plane)‖ / ‖(mkPt 2 0 : Plane)‖)) ∧
      ∃ (N : ℕ) (C : CongruentRegionDissection N),
        C.region = pgramSet 0 (mkPt 2 0) (mkPt 0 (Real.sqrt 3)) ∧
        ∃ σ : Equiv.Perm (Fin 3), (∀ t, angleAt C.model (σ t) = ![Real.pi / 3, Real.pi / 6, Real.pi / 2] t) ∧
          LegRat (sideOpp C.model (σ 0) / sideOpp C.model (σ 1)) (‖(mkPt 0 (Real.sqrt 3) : Plane)‖ / ‖(mkPt 2 0 : Plane)‖) := by
  have hu : (mkPt 2 0 : Plane) ≠ 0 := by
    intro h; have := congrArg (fun x : Plane => x 0) h; simp at this
  have hw : (mkPt 0 (Real.sqrt 3) : Plane) ≠ 0 := by
    intro h; have := congrArg (fun x : Plane => x 1) h; simp at this
  have hperp : (mkPt 2 0 : Plane) 0 * (mkPt 0 (Real.sqrt 3) : Plane) 0 + (mkPt 2 0 : Plane) 1 * (mkPt 0 (Real.sqrt 3) : Plane) 1 = 0 := by simp
  have hpi := Real.pi_pos
  have hr : Real.sin (Real.pi / 3) / Real.sin (Real.pi / 6) =
      ((2 : ℚ) : ℝ) * (‖(mkPt 0 (Real.sqrt 3) : Plane)‖ / ‖(mkPt 2 0 : Plane)‖) := by
    rw [norm_two0, norm_0s3, Real.sin_pi_div_three, Real.sin_pi_div_six]; push_cast; ring
  have hcond : L3xxB.Cond ![Real.pi / 3, Real.pi / 6, Real.pi / 2] (‖(mkPt 0 (Real.sqrt 3) : Plane)‖ / ‖(mkPt 2 0 : Plane)‖) :=
    ⟨0, 1, 2, by decide, by decide, by decide, by simp, 2, Or.inl (by simpa using hr)⟩
  obtain ⟨N, C, hreg, σ, hσ⟩ := (L3xxB.thm36_iff (O := 0) hu hw hperp (Real.pi / 3) (Real.pi / 6) (Real.pi / 2)
    (by positivity) (by positivity) (by positivity) (by ring)).mpr hcond
  have hj : angleAt C.model (σ 2) = Real.pi / 2 := by simpa using hσ 2
  refine ⟨hu, hw, ⟨2, by norm_num, hr⟩, N, C, hreg, σ, hσ, ?_⟩
  exact Erdos634.Laczkovich.L2B7F.lemma38 C 0 _ _ hu hw hperp hreg (σ 0) (σ 1) (σ 2)
    (fun h => absurd (σ.injective h) (by decide)) (fun h => absurd (σ.injective h) (by decide))
    (fun h => absurd (σ.injective h) (by decide)) hj

end Erdos634.Laczkovich.VW1

#print axioms Erdos634.Laczkovich.VW1.vw_lemma32_PT
#print axioms Erdos634.Laczkovich.VW1.vw_lem38_regular
#print axioms Erdos634.Laczkovich.VW1.vw_thm36_PT
#print axioms Erdos634.Laczkovich.VW1.vw_cor37_square
#print axioms Erdos634.Laczkovich.VW1.vw_thm36_q2
