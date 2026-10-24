import Mathlib
import Erdos634.CertBridge
import Erdos634.CertCoord
import Erdos634.Draft.L32Fan3C

/-!
# DCG 48 (2012) Remark 2.3, N = 4, part A: the kite polygon

NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012), Remark 2.3), Beeson-Zhang.  Formalization debt.

For `b > 1`: the strictly convex kite `X = (0,0)`, `P = (1,1)`, `Q = (0,b)`, `P' = (-1,1)` (counterclockwise) as a `ConvPoly 4`.
-/

namespace Erdos634.Draft.L32Fan4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.AreaDet Erdos634.Draft.LaczFormal.Thm21

variable (b : ℝ) (hb : 1 < b)
include hb

noncomputable def kiteV : Fin 4 → Plane := ![mkPt 0 0, mkPt 1 1, mkPt 0 b, mkPt (-1) 1]

theorem kite_left : ∀ i j : Fin 4, j ≠ i → j ≠ i + 1 → 0 < cross2 (kiteV b (i + 1) - kiteV b i) (kiteV b j - kiteV b i) := by
  intro i j h1 h2
  fin_cases i <;> fin_cases j <;> simp at h1 h2 ⊢ <;>
    simp [kiteV, cross2, mkPt_zero, mkPt_one] <;> nlinarith [hb]

noncomputable def kite : ConvPoly 4 := ⟨kiteV b, by norm_num, kite_left b hb⟩

omit hb in
theorem carrier_convex {M : ℕ} [NeZero M] (P : ConvPoly M) : Convex ℝ P.carrier := by
  intro x hx y hy s t hs ht hst i
  have h1 := hx i
  have h2 := hy i
  obtain rfl : s = 1 - t := by linarith
  simp only [cross2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2 ⊢
  nlinarith [mul_nonneg hs h1, mul_nonneg ht h2]

theorem kite_mem_iff (x : Plane) : x ∈ (kite b hb).carrier ↔
    0 ≤ x 1 - x 0 ∧ 0 ≤ b - x 1 - b * x 0 + x 0 ∧ 0 ≤ b - x 1 + (b - 1) * x 0 ∧ 0 ≤ x 0 + x 1 := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp [kite, kiteV, cross2, mkPt_zero, mkPt_one] at h0 h1 h2 h3
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨c0, c1, c2, c3⟩ i
    fin_cases i <;> simp [kite, kiteV, cross2, mkPt_zero, mkPt_one] <;> linarith

theorem hdR : det3 0 0 1 1 0 b ≠ 0 := by simp only [det3]; nlinarith
theorem hdL : det3 0 0 (-1) 1 0 b ≠ 0 := by simp only [det3]; nlinarith
theorem hdL' : 0 < det3 0 0 0 b (-1) 1 := by simp only [det3]; nlinarith
theorem hdR' : 0 < det3 0 0 1 1 0 b := by simp only [det3]; nlinarith

/-- right half `(X, P, Q)` and left half `(X, P', Q)`: mirror images across `x = 0`. -/
noncomputable def tileR : Tri := mkTri 0 0 1 1 0 b (hdR b hb)
noncomputable def tileL : Tri := mkTri 0 0 (-1) 1 0 b (hdL b hb)
noncomputable def tileL' : Tri := mkTri 0 0 0 b (-1) 1 (hdL' b hb).ne'
noncomputable def tileF : Fin 2 → Tri := ![tileR b hb, tileL b hb]

theorem tileR_pts : (tileR b hb).pts = ![mkPt 0 0, mkPt 1 1, mkPt 0 b] := mkTri_pts _ _ _ _ _ _ _
theorem tileL_pts : (tileL b hb).pts = ![mkPt 0 0, mkPt (-1) 1, mkPt 0 b] := mkTri_pts _ _ _ _ _ _ _
theorem tileL'_pts : (tileL' b hb).pts = ![mkPt 0 0, mkPt 0 b, mkPt (-1) 1] := mkTri_pts _ _ _ _ _ _ _

theorem tileL_carrier : (tileL b hb).carrier = (tileL' b hb).carrier := by
  unfold Tri.carrier
  rw [tileL_pts, tileL'_pts]
  congr 1
  ext x
  simp only [Set.mem_range, Fin.exists_fin_succ]
  simp
  tauto

omit hb in
theorem mk_coords (x : Plane) : x = mkPt (x 0) (x 1) := by
  ext i; fin_cases i <;> simp [mkPt_zero, mkPt_one]

theorem tileR_sub : (tileR b hb).carrier ⊆ (kite b hb).carrier := by
  show Tri.carrier (tileR b hb) ⊆ _
  unfold Tri.carrier
  rw [tileR_pts]
  apply convexHull_min _ (carrier_convex (kite b hb))
  rintro p ⟨i, rfl⟩
  fin_cases i <;> simp [kite_mem_iff, mkPt_zero, mkPt_one] <;> (repeat' apply And.intro) <;>
    nlinarith

theorem tileL_sub : (tileL b hb).carrier ⊆ (kite b hb).carrier := by
  show Tri.carrier (tileL b hb) ⊆ _
  unfold Tri.carrier
  rw [tileL_pts]
  apply convexHull_min _ (carrier_convex (kite b hb))
  rintro p ⟨i, rfl⟩
  fin_cases i <;> simp [kite_mem_iff, mkPt_zero, mkPt_one] <;> (repeat' apply And.intro) <;>
    nlinarith

theorem kite_sub_union : (kite b hb).carrier ⊆ (tileR b hb).carrier ∪ (tileL b hb).carrier := by
  intro x hx
  rw [kite_mem_iff] at hx
  obtain ⟨c0, c1, c2, c3⟩ := hx
  rcases le_total 0 (x 0) with ha | ha
  · left
    rw [mk_coords x]
    exact mem_carrier_of_dets (hdR' b hb) (by simp only [det3]; nlinarith) (by simp only [det3]; nlinarith)
      (by simp only [det3]; nlinarith)
  · right
    rw [tileL_carrier, mk_coords x]
    exact mem_carrier_of_dets (hdL' b hb) (by simp only [det3]; nlinarith) (by simp only [det3]; nlinarith)
      (by simp only [det3]; nlinarith)

theorem kite_region : (kite b hb).carrier = ⋃ i, (tileF b hb i).carrier := by
  apply Set.Subset.antisymm
  · intro x hx
    rcases kite_sub_union b hb hx with h | h
    · exact Set.mem_iUnion.mpr ⟨0, h⟩
    · exact Set.mem_iUnion.mpr ⟨1, h⟩
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    fin_cases i
    · exact tileR_sub b hb hi
    · exact tileL_sub b hb hi

end Erdos634.Draft.L32Fan4
