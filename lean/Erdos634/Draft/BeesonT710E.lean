import Mathlib
import Erdos634.Draft.BeesonT710D

/-!
# Beeson 1206.1974v7 Theorem 7.10, construction half, part E: `biquadH`, `biquadISO` (clause (ii), "if")

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974v7, Theorem 7.10 (ii)), Beeson-Rosu, Zhang, Laczkovich, Herdt.
See `BeesonT710D` for the construction.
-/

namespace Erdos634.Draft.BeesonT710

open Erdos634.Geometry Erdos634.CertCoord Erdos634.MirrorGauge Erdos634.AreaDet Erdos634.Subdivision MeasureTheory

theorem biquadH_core (P R w : ℝ) (p r : ℕ) (hp : 0 < p) (hr : 0 < r) (hPe : P = p) (hRe : R = r)
    (hP : 0 < P) (hR : 0 < R) (hw0 : 0 < w) (hw : (P ^ 2 + R ^ 2) * w ^ 2 = 1) :
    ∃ (hX : 0 < Xs P R w) (hY : 0 < Ys P R w) (D : CongruentDissection (p * p + r * r)),
      D.target = Hm (Xs P R w) (Ys P R w) hX hY ∧ D.model = Hm P R hP hR := by
  have hXs := Xs_pos hP hR hw0
  have hYs := Ys_pos hP hR hw0
  have hFx : 0 < Fx P R w := by unfold Fx; positivity
  have hFy : 0 < Fy P R w := by unfold Fy; positivity
  have hq : 0 < P ^ 2 + R ^ 2 := by positivity
  let T1 := mkTri (Fx P R w) (Fy P R w) (Fx P R w + P ^ 2 * w) (Fy P R w - P * R * w)
      (Fx P R w - R ^ 2 * w) (Fy P R w - P * R * w) (det_T1 hP hR hw)
  let T2 := mkTri (Fx P R w) (Fy P R w) (Fx P R w - P * R * w) (Fy P R w - P ^ 2 * w)
      (Fx P R w - P * R * w) (Fy P R w + R ^ 2 * w) (det_T2 hP hR hw)
  have dS1 : det3 (Fx P R w) (Fy P R w) (Xs P R w) 0 0 0 ≠ 0 := by
    rw [det_S1 hP hR hw]; exact neg_ne_zero.mpr (by positivity)
  have dS2 : det3 (Fx P R w) (Fy P R w) 0 0 0 (Ys P R w) ≠ 0 := by
    rw [det_S2 hP hR hw]; exact neg_ne_zero.mpr (by positivity)
  let S1 := mkTri (Fx P R w) (Fy P R w) (Xs P R w) 0 0 0 dS1
  let S2 := mkTri (Fx P R w) (Fy P R w) 0 0 0 (Ys P R w) dS2
  have c1 : (Hm P R hP hR).Congruent T1 := by
    refine Erdos634.SssCongruent.congruent_of_dist_three (dist_mk_eq ?_) (dist_mk_eq ?_) (dist_mk_eq ?_)
    · linear_combination (-(P ^ 2)) * hw
    · linear_combination (-(P ^ 2 + R ^ 2)) * hw
    · linear_combination (-(R ^ 2)) * hw
  have c2 : (Hm P R hP hR).Congruent T2 := by
    refine Erdos634.SssCongruent.congruent_of_dist_three (dist_mk_eq ?_) (dist_mk_eq ?_) (dist_mk_eq ?_)
    · linear_combination (-(P ^ 2)) * hw
    · linear_combination (-(P ^ 2 + R ^ 2)) * hw
    · linear_combination (-(R ^ 2)) * hw
  let D1 := cdLadder T1 (Hm P R hP hR) c1 p hp
  let D2 := cdLadder T2 (Hm P R hP hR) c2 r hr
  have hp' : (p : ℝ) = P := hPe.symm
  have hr' : (r : ℝ) = R := hRe.symm
  have h1 : D1.target = S1 := by
    apply tri_ext
    show (ladderT T1 p hp).target.pts = _
    rw [ladderT_target_pts]
    funext i; fin_cases i
    · rfl
    · ext j; fin_cases j <;> simp [T1, S1, mkTri_pts, mkPt_zero, mkPt_one, hp', Fx, Fy, Xs] <;> ring
    · ext j; fin_cases j <;> simp [T1, S1, mkTri_pts, mkPt_zero, mkPt_one, hp', Fx, Fy, Xs] <;> ring
  have h2 : D2.target = S2 := by
    apply tri_ext
    show (ladderT T2 r hr).target.pts = _
    rw [ladderT_target_pts]
    funext i; fin_cases i
    · rfl
    · ext j; fin_cases j <;> simp [T2, S2, mkTri_pts, mkPt_zero, mkPt_one, hr', Fx, Fy, Ys] <;> ring
    · ext j; fin_cases j <;> simp [T2, S2, mkTri_pts, mkPt_zero, mkPt_one, hr', Fx, Fy, Ys] <;> ring
  -- containment in H
  have hDH : 0 < det3 0 0 (Xs P R w) 0 0 (Ys P R w) := by simp only [det3]; nlinarith [mul_pos hXs hYs]
  have hmem : ∀ a b : ℝ, 0 ≤ det3 a b (Xs P R w) 0 0 (Ys P R w) → 0 ≤ det3 0 0 a b 0 (Ys P R w) →
      0 ≤ det3 0 0 (Xs P R w) 0 a b → mkPt a b ∈ (Hm (Xs P R w) (Ys P R w) hXs hYs).carrier :=
    fun a b h0 h1 h2 => mem_carrier_of_dets hDH h0 h1 h2
  have hF : mkPt (Fx P R w) (Fy P R w) ∈ (Hm (Xs P R w) (Ys P R w) hXs hYs).carrier := by
    refine hmem _ _ (le_of_eq ?_) ?_ ?_
    · simp only [det3, Fx, Fy, Xs, Ys]; ring
    · simp only [det3]; nlinarith [mul_pos hFx hYs]
    · simp only [det3]; nlinarith [mul_pos hXs hFy]
  have hP1 : mkPt (Xs P R w) 0 ∈ (Hm (Xs P R w) (Ys P R w) hXs hYs).carrier := by
    refine hmem _ _ (by simp only [det3]; nlinarith) ?_ ?_
    · simp only [det3]; nlinarith [mul_pos hXs hYs]
    · simp only [det3]; nlinarith
  have hP0 : mkPt 0 0 ∈ (Hm (Xs P R w) (Ys P R w) hXs hYs).carrier := by
    refine hmem _ _ ?_ ?_ ?_
    · simp only [det3]; nlinarith [mul_pos hXs hYs]
    · simp only [det3]; nlinarith
    · simp only [det3]; nlinarith
  have hP2 : mkPt 0 (Ys P R w) ∈ (Hm (Xs P R w) (Ys P R w) hXs hYs).carrier := by
    refine hmem _ _ ?_ ?_ ?_
    · simp only [det3]; nlinarith [mul_pos hXs hYs]
    · simp only [det3]; nlinarith [hYs]
    · simp only [det3]; nlinarith
  have hs1 : S1.carrier ⊆ (Hm (Xs P R w) (Ys P R w) hXs hYs).carrier :=
    carrier_subset_of_pts _ _ (fun i => by fin_cases i <;> assumption)
  have hs2 : S2.carrier ⊆ (Hm (Xs P R w) (Ys P R w) hXs hYs).carrier :=
    carrier_subset_of_pts _ _ (fun i => by fin_cases i <;> assumption)
  -- separation by the altitude line
  have hFne : mkPt (Fx P R w) (Fy P R w) ≠ 0 := mkPt_ne_zero _ _ hFx.ne'
  have hf1 : ∀ y ∈ S1.carrier, crossL (mkPt (Fx P R w) (Fy P R w)) y ≤ 0 := by
    refine Tri.carrier_subset_halfplane _ _ _ (fun i => ?_)
    rw [crossL_apply]
    fin_cases i
    · simp [S1, cross, mkPt_zero, mkPt_one]; ring_nf; exact le_refl _
    · simp [S1, cross, mkPt_zero, mkPt_one]; nlinarith [mul_pos hFy hXs]
    · simp [S1, cross, mkPt_zero, mkPt_one]
  have hf2 : ∀ y ∈ S2.carrier, (-crossL (mkPt (Fx P R w) (Fy P R w))) y ≤ 0 := by
    refine Tri.carrier_subset_halfplane _ _ _ (fun i => ?_)
    rw [LinearMap.neg_apply, crossL_apply]
    fin_cases i
    · simp [S2, cross, mkPt_zero, mkPt_one]; ring_nf; exact le_refl _
    · simp [S2, cross, mkPt_zero, mkPt_one]
    · simp [S2, cross, mkPt_zero, mkPt_one]; nlinarith [mul_pos hFx hYs]
  have hvol : volume S1.carrier + volume S2.carrier = volume (Hm (Xs P R w) (Ys P R w) hXs hYs).carrier := by
    rw [volume_eq_det_mul S1, volume_eq_det_mul S2, volume_carrier_Hm]
    simp only [S1, S2, detTri_mkTri, det_S1 hP hR hw, det_S2 hP hR hw, det_HH hP hR hw hw0]
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2
    rw [abs_neg, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    ring
  exact ⟨hXs, hYs, combine2 _ S1 S2 D1 D2 h1 h2 rfl hs1 hs2 _ (crossL_ne_zero hFne) hf1 hf2 hvol, rfl, rfl⟩

end Erdos634.Draft.BeesonT710
