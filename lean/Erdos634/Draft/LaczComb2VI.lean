import Mathlib
import Erdos634.CertCoord
import Erdos634.Draft.LaczComb2VH
import Erdos634.Draft.L1990Thm1H

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 2 -- witness for the hypotheses

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 2), Beeson-Zhang.
Formalization debt, not progress on the /goal outcomes.

Witness (V4): the unit square cut along a diagonal into two right isosceles triangles (`L1990T1H.squareRegion`).  Both
hypotheses of `laczkovich1990_thm2_verbatim` hold: `R.region = convexHull (range vsq)` by `rfl`, and the two corners
`(0,0)`, `(1,1)` are extreme points with coordinates `0, 1` in every subfield, in particular in `F_A`.  So the theorem is
not vacuous, and its conclusion is exhibited for the square.
-/

namespace Erdos634.Laczkovich.LaczComb2V

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Laczkovich.L1990T1H

theorem origin_extreme_Sq : (mkPt 0 0 : Plane) ∈ Sq.extremePoints ℝ := by
  refine ⟨by simp [Sq], fun x₁ hx₁ x₂ hx₂ hseg => ?_⟩
  obtain ⟨a, b, ha, hb, hab, h⟩ := hseg
  have h0 := congrArg (fun v : Plane => v 0) h
  have h1 := congrArg (fun v : Plane => v 1) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one] at h0 h1
  obtain ⟨a1, b1, c1, d1⟩ := hx₁
  obtain ⟨a2, b2, c2, d2⟩ := hx₂
  have e10 : x₁ 0 = 0 := by nlinarith [mul_nonneg ha.le a1, mul_nonneg hb.le a2, mul_pos ha hb]
  have e20 : x₂ 0 = 0 := by nlinarith [mul_nonneg ha.le a1, mul_nonneg hb.le a2, mul_pos ha hb]
  have e11 : x₁ 1 = 0 := by nlinarith [mul_nonneg ha.le c1, mul_nonneg hb.le c2, mul_pos ha hb]
  have e21 : x₂ 1 = 0 := by nlinarith [mul_nonneg ha.le c1, mul_nonneg hb.le c2, mul_pos ha hb]
  ext m; fin_cases m
  · simpa using e10
  · simpa using e11

theorem corner_extreme_Sq : (mkPt 1 1 : Plane) ∈ Sq.extremePoints ℝ := by
  refine ⟨by simp [Sq], fun x₁ hx₁ x₂ hx₂ hseg => ?_⟩
  obtain ⟨a, b, ha, hb, hab, h⟩ := hseg
  have h0 := congrArg (fun v : Plane => v 0) h
  have h1 := congrArg (fun v : Plane => v 1) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one] at h0 h1
  obtain ⟨a1, b1, c1, d1⟩ := hx₁
  obtain ⟨a2, b2, c2, d2⟩ := hx₂
  have e10 : x₁ 0 = 1 := by nlinarith [mul_nonneg ha.le (sub_nonneg.2 b1), mul_nonneg hb.le (sub_nonneg.2 b2), mul_pos ha hb]
  have e20 : x₂ 0 = 1 := by nlinarith [mul_nonneg ha.le (sub_nonneg.2 b1), mul_nonneg hb.le (sub_nonneg.2 b2), mul_pos ha hb]
  have e11 : x₁ 1 = 1 := by nlinarith [mul_nonneg ha.le (sub_nonneg.2 d1), mul_nonneg hb.le (sub_nonneg.2 d2), mul_pos ha hb]
  have e21 : x₂ 1 = 1 := by nlinarith [mul_nonneg ha.le (sub_nonneg.2 d1), mul_nonneg hb.le (sub_nonneg.2 d2), mul_pos ha hb]
  ext m; fin_cases m
  · simpa using e10
  · simpa using e11

theorem square_hK : ∃ p ∈ (squareRegion.region).extremePoints ℝ, ∃ q ∈ (squareRegion.region).extremePoints ℝ,
    p ≠ q ∧ p 0 ∈ cotFieldA squareRegion ∧ p 1 ∈ cotFieldA squareRegion ∧
      q 0 ∈ cotFieldA squareRegion ∧ q 1 ∈ cotFieldA squareRegion := by
  have h00 : (mkPt 0 0 : Plane) ∈ convexHull ℝ (Set.range vsq) := subset_convexHull ℝ _ ⟨0, by simp [vsq]⟩
  have h11 : (mkPt 1 1 : Plane) ∈ convexHull ℝ (Set.range vsq) := subset_convexHull ℝ _ ⟨2, by simp [vsq]⟩
  refine ⟨mkPt 0 0, inter_extremePoints_subset_extremePoints_of_subset hull_vsq ⟨h00, origin_extreme_Sq⟩,
    mkPt 1 1, inter_extremePoints_subset_extremePoints_of_subset hull_vsq ⟨h11, corner_extreme_Sq⟩, ?_, ?_⟩
  · intro h
    have := congrArg (fun v : Plane => v 0) h
    simp at this
  · simp only [mkPt_zero, mkPt_one]
    exact ⟨Subfield.zero_mem _, Subfield.zero_mem _, Subfield.one_mem _, Subfield.one_mem _⟩

/-- **Witness**: Theorem 2 applied to the unit square cut along a diagonal. -/
theorem square_witness_thm2 :
    (∀ w ∈ (squareRegion.region).extremePoints ℝ, w 0 ∈ cotFieldA squareRegion ∧ w 1 ∈ cotFieldA squareRegion) ∧
    (∀ (i : Fin 2) (k : Fin 3), (squareRegion.tile i).pts k 0 ∈ cotFieldA squareRegion ∧
      (squareRegion.tile i).pts k 1 ∈ cotFieldA squareRegion) :=
  laczkovich1990_thm2_verbatim squareRegion vsq rfl square_hK

end Erdos634.Laczkovich.LaczComb2V

#print axioms Erdos634.Laczkovich.LaczComb2V.square_witness_thm2
