import Mathlib
import Erdos634.Draft.BeesonT710H0

/-!
# Beeson 1206.1974v7 Thm 7.10 (iv), separating lines and volumes.  NOTE, UNAUDITED.  Credit: Beeson, Rosu, Zhang, Laczkovich, Herdt.
-/

namespace Erdos634.Draft.BeesonT710

open Erdos634.Geometry Erdos634.CertCoord Erdos634.AreaDet MeasureTheory

variable {a u : ℝ}

theorem hgP1 (ha : 0 < a) (hu : 0 < u) : ∀ y ∈ (Hm a u ha hu).carrier, crossL (mkPt a (-u)) y ≤ a * u := by
  have hau := mul_pos ha hu
  refine Tri.carrier_subset_halfplane _ _ _ (fun i => ?_)
  rw [crossL_apply]
  fin_cases i <;> simp [Hm, cross, mkPt_zero, mkPt_one] <;> nlinarith

theorem hgABE (ha : 0 < a) (hu : 0 < u) : ∀ y ∈ (ABEt a u ha hu).carrier, (-crossL (mkPt a (-u))) y ≤ -(a * u) := by
  have hau := mul_pos ha hu
  refine Tri.carrier_subset_halfplane _ _ _ (fun i => ?_)
  rw [LinearMap.neg_apply, crossL_apply]
  fin_cases i <;> simp [ABEt, cross, mkPt_zero, mkPt_one] <;> nlinarith

theorem hhP3 (ha : 0 < a) (hu : 0 < u) : ∀ y ∈ (P3t a u ha hu).carrier, crossL (mkPt (a / 2) (u / 2)) y ≤ a * u / 2 := by
  have hau := mul_pos ha hu
  refine Tri.carrier_subset_halfplane _ _ _ (fun i => ?_)
  rw [crossL_apply]
  fin_cases i <;> simp [P3t, cross, mkPt_zero, mkPt_one] <;> nlinarith

theorem hhP2 (ha : 0 < a) (hu : 0 < u) : ∀ y ∈ (P2t a u ha hu).carrier, (-crossL (mkPt (a / 2) (u / 2))) y ≤ -(a * u / 2) := by
  have hau := mul_pos ha hu
  refine Tri.carrier_subset_halfplane _ _ _ (fun i => ?_)
  rw [LinearMap.neg_apply, crossL_apply]
  fin_cases i <;> simp [P2t, cross, mkPt_zero, mkPt_one] <;> nlinarith

theorem vP3 (ha : 0 < a) (hu : 0 < u) : volume (P3t a u ha hu).carrier = ENNReal.ofReal (a * u) * volume stdCarrier := by
  rw [volume_eq_det_mul]; simp only [P3t, detTri_mkTri, dP3, abs_neg, abs_of_pos (mul_pos ha hu)]

theorem vP2 (ha : 0 < a) (hu : 0 < u) : volume (P2t a u ha hu).carrier = ENNReal.ofReal (a * u) * volume stdCarrier := by
  rw [volume_eq_det_mul]; simp only [P2t, detTri_mkTri, dP2, abs_of_pos (mul_pos ha hu)]

theorem vABE (ha : 0 < a) (hu : 0 < u) : volume (ABEt a u ha hu).carrier = ENNReal.ofReal (2 * (a * u)) * volume stdCarrier := by
  rw [volume_eq_det_mul]; simp only [ABEt, detTri_mkTri, dA ha hu, abs_of_pos (by positivity : 0 < 2 * (a * u))]

end Erdos634.Draft.BeesonT710
