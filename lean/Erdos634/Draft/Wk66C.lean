import Mathlib
import Erdos634.Draft.Wk66B

/-!
# Wk66C: an equilateral triangle in a side frame is three symmetric trapezoids with angles `pi/3, 2 pi/3` (atom T3-6b, part 3)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Theorem 2 (`n = 3`).
* `Z1_iff, Z2_iff, Z3_iff`: the pieces of `Wk66B` in frame coordinates (`x = fx - xb`, `y = fy`);
* `tri_union`: `carrier (triB ..) = Z1 u Z2 u Z3`; `tri_disj`: pairwise disjoint interiors (separating lines `s x + y = 2sL/3`, `y = sL/6`, `s x - y = sL/3`);
* `Z_isSymTrap`: each piece is `IsSymTrap (pi/3) delta` (model `c = cot (pi/3) = s/3`, bases `2L/3`, `L/3`, height `sL/6`);
* **`tri_trapDec`**: `TrapDec (pi/3) delta (triB hu O xb L hL).carrier 3` for every `delta`.
-/

namespace Erdos634.Draft.Wk66

open scoped Classical Fin.NatCast RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk38

noncomputable def Z1 (u O : Plane) (xb L : ℝ) : Set Plane := ZZ u O xb 0 1 0 0 1 L
noncomputable def Z2 (u O : Plane) (xb L : ℝ) : Set Plane :=
  ZZ u O (xb + 2 * L / 3) (Real.sqrt 3 * L / 3) (1 / 2) (-(Real.sqrt 3 / 2)) (-(Real.sqrt 3 / 2)) (-(1 / 2)) L
noncomputable def Z3 (u O : Plane) (xb L : ℝ) : Set Plane :=
  ZZ u O (xb + L / 2) (Real.sqrt 3 * L / 2) (-(1 / 2)) (-(Real.sqrt 3 / 2)) (Real.sqrt 3 / 2) (-(1 / 2)) L

theorem orth2 : (1 / 2 : ℝ) ^ 2 + (-(Real.sqrt 3 / 2)) ^ 2 = 1 ∧ (-(Real.sqrt 3 / 2)) ^ 2 + (-(1 / 2 : ℝ)) ^ 2 = 1 ∧
    (1 / 2 : ℝ) * (-(Real.sqrt 3 / 2)) + (-(Real.sqrt 3 / 2)) * (-(1 / 2)) = 0 := by
  have := sq3'
  refine ⟨by nlinarith, by nlinarith, by ring⟩

theorem orth3 : (-(1 / 2 : ℝ)) ^ 2 + (-(Real.sqrt 3 / 2)) ^ 2 = 1 ∧ (Real.sqrt 3 / 2) ^ 2 + (-(1 / 2 : ℝ)) ^ 2 = 1 ∧
    (-(1 / 2 : ℝ)) * (Real.sqrt 3 / 2) + (-(Real.sqrt 3 / 2)) * (-(1 / 2)) = 0 := by
  have := sq3'
  refine ⟨by nlinarith, by nlinarith, by ring⟩

section
variable {u : Plane} (hu : ‖u‖ = 1) (O : Plane) (xb L : ℝ) (hL : 0 < L) (z : Plane)
include hu hL

theorem Z1_iff : z ∈ Z1 u O xb L ↔
    0 ≤ fy O u z ∧ fy O u z ≤ Real.sqrt 3 * L / 6 ∧ fy O u z ≤ Real.sqrt 3 * (fx O u z - xb) ∧
      Real.sqrt 3 * (fx O u z - xb) + fy O u z ≤ 2 * Real.sqrt 3 * L / 3 := by
  unfold Z1 ZZ pieceR
  rw [mem_fr hu O (by norm_num) (by norm_num) (by norm_num)]
  simp only [trapCoords, Set.mem_setOf_eq, one_mul, zero_mul, add_zero, zero_add, sub_zero]
  exact R1 _ _ L hL

theorem Z2_iff : z ∈ Z2 u O xb L ↔
    0 ≤ fy O u z ∧ Real.sqrt 3 * (fx O u z - xb) + fy O u z ≤ Real.sqrt 3 * L ∧
      2 * Real.sqrt 3 * L / 3 ≤ Real.sqrt 3 * (fx O u z - xb) + fy O u z ∧
      Real.sqrt 3 * L / 3 ≤ Real.sqrt 3 * (fx O u z - xb) - fy O u z := by
  unfold Z2 ZZ pieceR
  obtain ⟨o1, o2, o3⟩ := orth2
  rw [mem_fr hu O o1 o2 o3]
  simp only [trapCoords, Set.mem_setOf_eq]
  rw [show fx O u z - (xb + 2 * L / 3) = (fx O u z - xb) - 2 * L / 3 by ring]
  exact R2 _ _ L hL

theorem Z3_iff : z ∈ Z3 u O xb L ↔
    Real.sqrt 3 * L / 6 ≤ fy O u z ∧ fy O u z ≤ Real.sqrt 3 * (fx O u z - xb) ∧
      fy O u z ≤ Real.sqrt 3 * L - Real.sqrt 3 * (fx O u z - xb) ∧
      Real.sqrt 3 * (fx O u z - xb) - fy O u z ≤ Real.sqrt 3 * L / 3 := by
  unfold Z3 ZZ pieceR
  obtain ⟨o1, o2, o3⟩ := orth3
  rw [mem_fr hu O o1 o2 o3]
  simp only [trapCoords, Set.mem_setOf_eq]
  rw [show fx O u z - (xb + L / 2) = (fx O u z - xb) - L / 2 by ring]
  exact R3 _ _ L hL

theorem tri_union : (triB hu O xb L hL).carrier = ⋃ i : Fin 3, (![Z1 u O xb L, Z2 u O xb L, Z3 u O xb L] : Fin 3 → Set Plane) i := by
  have hs := sq3_pos'
  ext z
  rw [triB_carrier_iff hu O xb L hL, Set.mem_iUnion]
  constructor
  · rintro ⟨a, b, c⟩
    rcases le_or_gt (fy O u z) (Real.sqrt 3 * L / 6) with h1 | h1
    · rcases le_or_gt (Real.sqrt 3 * (fx O u z - xb) + fy O u z) (2 * Real.sqrt 3 * L / 3) with h2 | h2
      · exact ⟨0, (Z1_iff hu O xb L hL z).mpr ⟨a, h1, b, h2⟩⟩
      · refine ⟨1, (Z2_iff hu O xb L hL z).mpr ⟨a, by nlinarith, h2.le, by nlinarith⟩⟩
    · rcases le_or_gt (Real.sqrt 3 * (fx O u z - xb) - fy O u z) (Real.sqrt 3 * L / 3) with h2 | h2
      · exact ⟨2, (Z3_iff hu O xb L hL z).mpr ⟨h1.le, b, by nlinarith, h2⟩⟩
      · refine ⟨1, (Z2_iff hu O xb L hL z).mpr ⟨a, by nlinarith, by nlinarith, h2.le⟩⟩
  · rintro ⟨i, hi⟩
    fin_cases i
    · obtain ⟨a, b, c, d⟩ := (Z1_iff hu O xb L hL z).mp hi
      exact ⟨a, c, by nlinarith⟩
    · obtain ⟨a, b, c, d⟩ := (Z2_iff hu O xb L hL z).mp hi
      exact ⟨a, by nlinarith, by nlinarith⟩
    · obtain ⟨a, b, c, d⟩ := (Z3_iff hu O xb L hL z).mp hi
      exact ⟨by nlinarith, b, by nlinarith⟩

end

section
variable {u : Plane} (hu : ‖u‖ = 1) (O : Plane)
include hu

theorem inner_lin (a b : ℝ) (z : Plane) :
    ⟪a • u + b • vv u, z⟫ = a * fx O u z + b * fy O u z + ⟪a • u + b • vv u, O⟫ := by
  have h := fpt_fco hu O z
  unfold fpt at h
  have e : z = O + (fx O u z • u + fy O u z • vv u) := by rw [← add_assoc]; exact h.symm
  conv_lhs => rw [e]
  rw [inner_add_right, inner_comb hu]
  ring

theorem disj_frame {S T : Set Plane} (a b r : ℝ) (hab : a ^ 2 + b ^ 2 ≠ 0)
    (hS : ∀ z ∈ S, a * fx O u z + b * fy O u z ≤ r) (hT : ∀ z ∈ T, r ≤ a * fx O u z + b * fy O u z) :
    Disjoint (interior S) (interior T) := by
  have hm : (a • u + b • vv u : Plane) ≠ 0 := by
    intro h
    have := norm_comb hu a b
    rw [h] at this
    simp at this
    exact hab (by linarith)
  refine disjoint_interior_of_halfplanes (m := a • u + b • vv u) hm (r := r + ⟪a • u + b • vv u, O⟫) ?_ ?_
  · intro z hz
    show ⟪a • u + b • vv u, z⟫ ≤ _
    rw [inner_lin hu O a b z]
    linarith [hS z hz]
  · intro z hz
    show _ ≤ ⟪a • u + b • vv u, z⟫
    rw [inner_lin hu O a b z]
    linarith [hT z hz]

end

section
variable {u : Plane} (hu : ‖u‖ = 1) (O : Plane) (xb L : ℝ) (hL : 0 < L)
include hu hL

theorem tri_disj12 : Disjoint (interior (Z1 u O xb L)) (interior (Z2 u O xb L)) := by
  have hs := sq3_pos'
  refine disj_frame hu O (Real.sqrt 3) 1 (2 * Real.sqrt 3 * L / 3 + Real.sqrt 3 * xb) (by positivity) ?_ ?_
  · intro z hz
    obtain ⟨a, b, c, d⟩ := (Z1_iff hu O xb L hL z).mp hz
    nlinarith
  · intro z hz
    obtain ⟨a, b, c, d⟩ := (Z2_iff hu O xb L hL z).mp hz
    nlinarith

theorem tri_disj13 : Disjoint (interior (Z1 u O xb L)) (interior (Z3 u O xb L)) := by
  have hs := sq3_pos'
  refine disj_frame hu O 0 1 (Real.sqrt 3 * L / 6) (by norm_num) ?_ ?_
  · intro z hz
    obtain ⟨a, b, c, d⟩ := (Z1_iff hu O xb L hL z).mp hz
    nlinarith
  · intro z hz
    obtain ⟨a, b, c, d⟩ := (Z3_iff hu O xb L hL z).mp hz
    nlinarith

theorem tri_disj32 : Disjoint (interior (Z3 u O xb L)) (interior (Z2 u O xb L)) := by
  have hs := sq3_pos'
  refine disj_frame hu O (Real.sqrt 3) (-1) (Real.sqrt 3 * L / 3 + Real.sqrt 3 * xb) (by positivity) ?_ ?_
  · intro z hz
    obtain ⟨a, b, c, d⟩ := (Z3_iff hu O xb L hL z).mp hz
    nlinarith
  · intro z hz
    obtain ⟨a, b, c, d⟩ := (Z2_iff hu O xb L hL z).mp hz
    nlinarith

theorem ZZ_isSymTrap (δ : ℝ) {p q a b c d : ℝ} (h1 : a ^ 2 + b ^ 2 = 1) (h2 : c ^ 2 + d ^ 2 = 1) (h3 : a * c + b * d = 0) :
    IsSymTrap (Real.pi / 3) δ (ZZ u O p q a b c d L) := by
  have hs := sq3_pos'
  have hss := sq3'
  refine ⟨O + p • u + q • vv u, a • u + b • vv u, c • u + d • vv u, 2 * L / 3, Real.sqrt 3 * L / 6, Real.sqrt 3 / 3,
    norm_cb hu h1, norm_cb hu h2, by rw [inner_comb hu]; exact h3, Or.inl (Erdos634.Draft.Wk55.cotR_pi_div_three).symm,
    by positivity, by positivity, ?_, rfl⟩
  nlinarith

theorem tri_trapDec (δ : ℝ) : TrapDec (Real.pi / 3) δ (triB hu O xb L hL).carrier 3 := by
  have s1 : IsSymTrap (Real.pi / 3) δ (Z1 u O xb L) :=
    ZZ_isSymTrap hu O L hL δ (by norm_num) (by norm_num) (by norm_num)
  have s2 : IsSymTrap (Real.pi / 3) δ (Z2 u O xb L) := by
    obtain ⟨o2a, o2b, o2c⟩ := orth2
    exact ZZ_isSymTrap hu O L hL δ o2a o2b o2c
  have s3 : IsSymTrap (Real.pi / 3) δ (Z3 u O xb L) := by
    obtain ⟨o3a, o3b, o3c⟩ := orth3
    exact ZZ_isSymTrap hu O L hL δ o3a o3b o3c
  have hZ : ∀ i : Fin 3, IsSymTrap (Real.pi / 3) δ
      ((![Z1 u O xb L, Z2 u O xb L, Z3 u O xb L] : Fin 3 → Set Plane) i) := by
    intro i; fin_cases i
    · exact s1
    · exact s2
    · exact s3
  refine ⟨Finset.univ.image (![Z1 u O xb L, Z2 u O xb L, Z3 u O xb L] : Fin 3 → Set Plane), ?_, ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simp)
  · intro T hT
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hT
    exact hZ i
  · rw [tri_union hu O xb L hL]
    ext z
    simp only [Set.mem_sUnion, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, Set.mem_iUnion]
    constructor
    · rintro ⟨T, ⟨i, rfl⟩, hz⟩; exact ⟨i, hz⟩
    · rintro ⟨i, hz⟩; exact ⟨_, ⟨i, rfl⟩, hz⟩
  · intro T hT T' hT' hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hT'
    fin_cases i <;> fin_cases j
    · exact absurd rfl hne
    · exact tri_disj12 hu O xb L hL
    · exact tri_disj13 hu O xb L hL
    · exact (tri_disj12 hu O xb L hL).symm
    · exact absurd rfl hne
    · exact (tri_disj32 hu O xb L hL).symm
    · exact (tri_disj13 hu O xb L hL).symm
    · exact tri_disj32 hu O xb L hL
    · exact absurd rfl hne

end

end Erdos634.Draft.Wk66
