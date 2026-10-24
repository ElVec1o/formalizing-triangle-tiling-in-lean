import Mathlib
import Erdos634.Draft.BeesonT710G

/-!
# Beeson 1206.1974v7 Thm 7.10 (iv), geometry lemmas for the three-piece dissection (see BeesonT710G for coordinates).
NOTE, UNAUDITED.  Credit: Beeson, Rosu, Zhang, Laczkovich, Herdt.
-/

namespace Erdos634.Draft.BeesonT710

open Erdos634.Geometry Erdos634.CertCoord Erdos634.AreaDet MeasureTheory

variable {a u : ℝ}

theorem dA (ha : 0 < a) (hu : 0 < u) : det3 a 0 0 (3 * u) 0 u = 2 * (a * u) := by simp only [det3]; ring
theorem dP2 : det3 (a / 2) (3 * u / 2) 0 (3 * u) 0 u = a * u := by simp only [det3]; ring
theorem dP3 : det3 (a / 2) (3 * u / 2) a 0 0 u = -(a * u) := by simp only [det3]; ring

noncomputable def ABEt (a u : ℝ) (ha : 0 < a) (hu : 0 < u) : Tri :=
  mkTri a 0 0 (3 * u) 0 u (by rw [dA ha hu]; positivity)
noncomputable def P2t (a u : ℝ) (ha : 0 < a) (hu : 0 < u) : Tri :=
  mkTri (a / 2) (3 * u / 2) 0 (3 * u) 0 u (by rw [dP2]; positivity)
noncomputable def P3t (a u : ℝ) (ha : 0 < a) (hu : 0 < u) : Tri :=
  mkTri (a / 2) (3 * u / 2) a 0 0 u (by rw [dP3]; exact neg_ne_zero.mpr (by positivity))

theorem sP2 (ha : 0 < a) (hu : 0 < u) : (P2t a u ha hu).carrier ⊆ (ABEt a u ha hu).carrier := by
  have hau := mul_pos ha hu
  have hD : 0 < det3 a 0 0 (3 * u) 0 u := by rw [dA ha hu]; positivity
  have m : ∀ x y : ℝ, 0 ≤ det3 x y 0 (3 * u) 0 u → 0 ≤ det3 a 0 x y 0 u → 0 ≤ det3 a 0 0 (3 * u) x y →
      mkPt x y ∈ (ABEt a u ha hu).carrier := fun x y h0 h1 h2 => mem_carrier_of_dets hD h0 h1 h2
  refine carrier_subset_of_pts _ _ (fun i => ?_)
  fin_cases i <;> exact m _ _ (by simp only [det3]; nlinarith) (by simp only [det3]; nlinarith) (by simp only [det3]; nlinarith)

theorem sP3 (ha : 0 < a) (hu : 0 < u) : (P3t a u ha hu).carrier ⊆ (ABEt a u ha hu).carrier := by
  have hau := mul_pos ha hu
  have hD : 0 < det3 a 0 0 (3 * u) 0 u := by rw [dA ha hu]; positivity
  have m : ∀ x y : ℝ, 0 ≤ det3 x y 0 (3 * u) 0 u → 0 ≤ det3 a 0 x y 0 u → 0 ≤ det3 a 0 0 (3 * u) x y →
      mkPt x y ∈ (ABEt a u ha hu).carrier := fun x y h0 h1 h2 => mem_carrier_of_dets hD h0 h1 h2
  refine carrier_subset_of_pts _ _ (fun i => ?_)
  fin_cases i <;> exact m _ _ (by simp only [det3]; nlinarith) (by simp only [det3]; nlinarith) (by simp only [det3]; nlinarith)

theorem sABE (ha : 0 < a) (hu : 0 < u) (h3 : 0 < 3 * u) :
    (ABEt a u ha hu).carrier ⊆ (Hm a (3 * u) ha h3).carrier := by
  have hau := mul_pos ha hu
  have hD : 0 < det3 0 0 a 0 0 (3 * u) := by simp only [det3]; nlinarith
  have m : ∀ x y : ℝ, 0 ≤ det3 x y a 0 0 (3 * u) → 0 ≤ det3 0 0 x y 0 (3 * u) → 0 ≤ det3 0 0 a 0 x y →
      mkPt x y ∈ (Hm a (3 * u) ha h3).carrier := fun x y h0 h1 h2 => mem_carrier_of_dets hD h0 h1 h2
  refine carrier_subset_of_pts _ _ (fun i => ?_)
  fin_cases i <;> exact m _ _ (by simp only [det3]; nlinarith) (by simp only [det3]; nlinarith) (by simp only [det3]; nlinarith)

theorem sP1 (ha : 0 < a) (hu : 0 < u) (h3 : 0 < 3 * u) :
    (Hm a u ha hu).carrier ⊆ (Hm a (3 * u) ha h3).carrier := by
  have hau := mul_pos ha hu
  have hD : 0 < det3 0 0 a 0 0 (3 * u) := by simp only [det3]; nlinarith
  have m : ∀ x y : ℝ, 0 ≤ det3 x y a 0 0 (3 * u) → 0 ≤ det3 0 0 x y 0 (3 * u) → 0 ≤ det3 0 0 a 0 x y →
      mkPt x y ∈ (Hm a (3 * u) ha h3).carrier := fun x y h0 h1 h2 => mem_carrier_of_dets hD h0 h1 h2
  refine carrier_subset_of_pts _ _ (fun i => ?_)
  fin_cases i <;> exact m _ _ (by simp only [Hm, mkTri_pts, det3, mkPt_zero, mkPt_one]; nlinarith)
    (by simp only [Hm, mkTri_pts, det3, mkPt_zero, mkPt_one]; nlinarith) (by simp only [Hm, mkTri_pts, det3, mkPt_zero, mkPt_one]; nlinarith)

end Erdos634.Draft.BeesonT710
