import Erdos634.Draft.Wk59C
import Erdos634.Draft.LaczFormalIIcIsoWitA
import Erdos634.CertCoord

/-!
# Wk59D: a concrete polygon in the PARALLELOGRAM branch of Theorem 2.1 (v): the equiangular octagon with sides `1,1,1,2,1,1,1,2`

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (DCG 48 (2012) 330-372, Thm 2.1 (v)).

`oct2`: vertices (with `h = sqrt 2 / 2`) `(0,0), (1,0), (1+h,h), (1+h,1+h), (1-h,1+3h), (-h,1+3h), (-2h,1+2h), (-2h,2h)`; edge vectors `(1,0),(h,h),(0,1),(-2h,2h),(-1,0),(-h,-h),(0,-1),(2h,-2h)`.
Sides `1,1,1,2,1,1,1,2` (rational, centrally symmetric), every angle `3 pi / 4`.  With `q = 1` (`alpha = beta = 3 pi / 8`, `gamma = pi / 4`, `k = 4`): `a_1..a_3 = 1` geometric, `a_4 = 2 > q^3 a_1 = 1`.
-/

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.CertCoord
open Erdos634.Draft.LaczFormal.IsoWit (hh hh_pos hh_sq)

namespace Erdos634.Draft.Wk59

noncomputable def ox : Fin 8 → ℝ := ![0, 1, 1 + hh, 1 + hh, 1 - hh, -hh, -2 * hh, -2 * hh]
noncomputable def oy : Fin 8 → ℝ := ![0, 0, hh, 1 + hh, 1 + 3 * hh, 1 + 3 * hh, 1 + 2 * hh, 2 * hh]
noncomputable def sv : Fin 8 → ℝ := ![1, 1, 1, 2, 1, 1, 1, 2]

noncomputable def oct2 : ConvPoly 8 where
  v := fun k => mkPt (ox k) (oy k)
  three_le := by norm_num
  left := by
    intro i j hji hji1
    have := hh_pos; have := hh_sq
    fin_cases i <;> fin_cases j <;> first | (exfalso; revert hji hji1; decide) | (simp [cross2, mkPt, ox, oy] <;> nlinarith)

theorem dist_of_sq (A B : Plane) (s : ℝ) (hs : 0 ≤ s) (h : (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 = s ^ 2) : dist A B = s := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  rw [h, Real.sqrt_sq hs]

theorem oct2_side (i : Fin 8) : oct2.side i = sv i := by
  have := hh_pos; have := hh_sq
  unfold ConvPoly.side
  apply dist_of_sq
  · fin_cases i <;> simp [sv]
  · fin_cases i <;> simp [oct2, mkPt, ox, oy, sv] <;> nlinarith

theorem angle_135 (A B C : Plane) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hu : ‖A - B‖ = s) (hw : ‖C - B‖ = t)
    (hin : (A 0 - B 0) * (C 0 - B 0) + (A 1 - B 1) * (C 1 - B 1) = -(hh * s * t)) :
    cornerAngle A B C = 3 * Real.pi / 4 := by
  unfold cornerAngle EuclideanGeometry.angle InnerProductGeometry.angle
  simp only [vsub_eq_sub]
  have hinner : inner ℝ (A - B) (C - B) = -(hh * s * t) := by
    rw [← hin]
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    ring
  rw [hinner, hu, hw]
  have e : -(hh * s * t) / (s * t) = Real.cos (3 * Real.pi / 4) := by
    have : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
    rw [this]; unfold hh; field_simp
  rw [e]
  apply Real.arccos_cos <;> nlinarith [Real.pi_pos]

theorem oct2_angle (i : Fin 8) : oct2.angle i = 3 * Real.pi / 4 := by
  have := hh_pos; have := hh_sq
  have h1 := oct2_side (i - 1)
  have h2 := oct2_side i
  have hs1 : 0 < sv (i - 1) := by fin_cases i <;> simp [sv]
  have hs2 : 0 < sv i := by fin_cases i <;> simp [sv]
  have hA : ‖oct2.v (i - 1) - oct2.v i‖ = sv (i - 1) := by
    rw [← dist_eq_norm, ← h1]; unfold ConvPoly.side; rw [sub_add_cancel]
  have hC : ‖oct2.v (i + 1) - oct2.v i‖ = sv i := by
    rw [← dist_eq_norm, dist_comm, ← h2]; rfl
  unfold ConvPoly.angle
  refine angle_135 _ _ _ _ _ hs1 hs2 hA hC ?_
  fin_cases i <;> simp [oct2, mkPt, ox, oy, sv] <;> nlinarith

theorem oct2_symm (i : Fin 8) : oct2.side i = oct2.side (i + Fin.ofNat 8 4) := by
  rw [oct2_side, oct2_side]; fin_cases i <;> simp [sv] <;> decide

theorem oct2_rat : RationalPoly oct2 := by
  intro i j
  rw [oct2_side, oct2_side]
  have h : ∀ i : Fin 8, sv i = 1 ∨ sv i = 2 := fun i => by fin_cases i <;> simp [sv]
  rcases h i with hi | hi <;> rcases h j with hj | hj <;> rw [hi, hj]
  · exact ⟨1, 1, one_pos, one_pos, by norm_num⟩
  · exact ⟨2, 1, by norm_num, one_pos, by norm_num⟩
  · exact ⟨1, 2, one_pos, by norm_num, by norm_num⟩
  · exact ⟨1, 1, one_pos, one_pos, by norm_num⟩

end Erdos634.Draft.Wk59

#print axioms Erdos634.Draft.Wk59.oct2_angle
#print axioms Erdos634.Draft.Wk59.oct2_side
#print axioms Erdos634.Draft.Wk59.oct2_rat
