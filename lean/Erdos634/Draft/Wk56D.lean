import Erdos634.Draft.Wk56C

/-!
# Wk56D: DCG 19 Theorem 2, case `n = 3`: the equilateral triangle is three congruent symmetric trapezoids

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Thm 2 (centre `O`, points `Q_i` on `P_{i-1}P_i` with `O Q_i ∥ P_i P_{i+1}`).
With `s = √3` and apothem `ρ`: `regPoly 3 ρ` has vertices `(-2ρ, 0), (ρ, ±sρ)`; the three rays from the centre at angles `-90°, 30°, 150°` cut it into three pieces
`Z1, Z2, Z3` (rotations of one another by `120°`), each a symmetric trapezoid with model `(c, b, h) = (s/3, 4s/3, 1)` scaled by `ρ` (parallel sides `4sρ/3`, `2sρ/3`).
* `SimTrapDec_of_fin`: a finite indexed family with union `S`, pairwise disjoint interiors, all `SimTrap c b h`, gives `SimTrapDec S`.
-/

namespace Erdos634.Draft.Wk56

open Erdos634.Geometry Erdos634.Draft.Wk38
open scoped RealInnerProductSpace Pointwise

theorem SimTrapDec_of_fin {m : ℕ} {P : Fin m → Set Plane} {S : Set Plane} {c b h : ℝ} (hh : 0 < h) (hb : 0 < b)
    (ht : 0 < b - 2 * h * c) (hP : ∀ i, SimTrap c b h (P i)) (hU : ⋃ i, P i = S)
    (hD : ∀ i j, i ≠ j → Disjoint (interior (P i)) (interior (P j))) : SimTrapDec S := by
  classical
  refine ⟨c, b, h, Finset.univ.image P, hh, hb, ht, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hT
    exact hP i
  · rw [← hU]
    ext z
    simp only [Set.mem_sUnion, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, Set.mem_iUnion]
    constructor
    · rintro ⟨T, ⟨i, rfl⟩, hz⟩; exact ⟨i, hz⟩
    · rintro ⟨i, hz⟩; exact ⟨P i, ⟨i, rfl⟩, hz⟩
  · intro T hT T' hT' hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hT'
    exact hD i j (fun e => hne (by rw [e]))

theorem forall_fin3 (P : ℕ → Prop) : (∀ k : Fin 3, P k) ↔ P 0 ∧ P 1 ∧ P 2 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨a, b, c⟩ k
    fin_cases k
    · exact a
    · exact b
    · exact c

theorem Ang3_0 : Ang 3 0 = 0 := by unfold Ang; push_cast; ring
theorem Ang3_1 : Ang 3 1 = Real.pi - Real.pi / 3 := by unfold Ang; push_cast; ring
theorem Ang3_2 : Ang 3 2 = Real.pi / 3 + Real.pi := by unfold Ang; push_cast; ring

theorem regPoly3_iff (ρ : ℝ) (z : Plane) :
    z ∈ regPoly 3 ρ ↔ z 0 ≤ ρ ∧ -(z 0 / 2) + Real.sqrt 3 / 2 * z 1 ≤ ρ ∧ -(z 0 / 2) - Real.sqrt 3 / 2 * z 1 ≤ ρ := by
  rw [mem_regPoly_iff, forall_fin3 (fun k => Real.cos (Ang 3 k) * z 0 + Real.sin (Ang 3 k) * z 1 ≤ ρ)]
  simp only [Ang3_0, Ang3_1, Ang3_2, Real.cos_zero, Real.sin_zero, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_add_pi,
    Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
  constructor
  · rintro ⟨a, b, c⟩
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨a, b, c⟩
    refine ⟨by linarith, by linarith, by linarith⟩

noncomputable def Z1 (ρ : ℝ) : Set Plane :=
  frImg (pt ρ (-(Real.sqrt 3 * ρ))) (pt 0 1) (pt (-1) 0) (trapCoords (Real.sqrt 3 / 3) (ρ * (4 * Real.sqrt 3 / 3)) (ρ * 1))
noncomputable def Z2 (ρ : ℝ) : Set Plane :=
  frImg (pt ρ (Real.sqrt 3 * ρ)) (pt (-(Real.sqrt 3 / 2)) (-(1 / 2))) (pt (1 / 2) (-(Real.sqrt 3 / 2)))
    (trapCoords (Real.sqrt 3 / 3) (ρ * (4 * Real.sqrt 3 / 3)) (ρ * 1))
noncomputable def Z3 (ρ : ℝ) : Set Plane :=
  frImg (pt (-(2 * ρ)) 0) (pt (Real.sqrt 3 / 2) (-(1 / 2))) (pt (1 / 2) (Real.sqrt 3 / 2))
    (trapCoords (Real.sqrt 3 / 3) (ρ * (4 * Real.sqrt 3 / 3)) (ρ * 1))

theorem frame2_ok : ‖pt (-(Real.sqrt 3 / 2)) (-(1 / 2))‖ = 1 ∧ ‖pt (1 / 2) (-(Real.sqrt 3 / 2))‖ = 1 ∧
    ⟪pt (-(Real.sqrt 3 / 2)) (-(1 / 2)), pt (1 / 2) (-(Real.sqrt 3 / 2))⟫ = 0 := by
  have hs := sq3
  refine ⟨norm_pt_eq_one (by nlinarith), norm_pt_eq_one (by nlinarith), ?_⟩
  rw [inner_eq]; simp only [pt_zero, pt_one]; nlinarith

theorem frame3_ok : ‖pt (Real.sqrt 3 / 2) (-(1 / 2))‖ = 1 ∧ ‖pt (1 / 2) (Real.sqrt 3 / 2)‖ = 1 ∧
    ⟪pt (Real.sqrt 3 / 2) (-(1 / 2)), pt (1 / 2) (Real.sqrt 3 / 2)⟫ = 0 := by
  have hs := sq3
  refine ⟨norm_pt_eq_one (by nlinarith), norm_pt_eq_one (by nlinarith), ?_⟩
  rw [inner_eq]; simp only [pt_zero, pt_one]; nlinarith

theorem Z1_iff (ρ : ℝ) (hρ : 0 < ρ) (z : Plane) :
    z ∈ Z1 ρ ↔ 0 ≤ z 0 ∧ z 0 ≤ ρ ∧ -(z 0 / 2) - Real.sqrt 3 / 2 * z 1 ≤ ρ ∧ Real.sqrt 3 * z 1 ≤ z 0 := by
  have hs := sq3
  have hp := sq3_pos
  unfold Z1
  rw [mem_frImg_iff (by apply norm_pt_eq_one; norm_num) (by apply norm_pt_eq_one; norm_num)
    (by rw [inner_eq]; simp)]
  simp only [trapCoords, Set.mem_setOf_eq, inner_eq, PiLp.sub_apply, pt_zero, pt_one]
  set s := Real.sqrt 3
  have a1 : s * s * z 1 = 3 * z 1 := by rw [hs]
  have a0 : s * s * z 0 = 3 * z 0 := by rw [hs]
  have ar : s * s * ρ = 3 * ρ := by rw [hs]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · nlinarith
    · nlinarith
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · nlinarith
    · nlinarith

theorem Z2_iff (ρ : ℝ) (hρ : 0 < ρ) (z : Plane) :
    z ∈ Z2 ρ ↔ z 0 ≤ Real.sqrt 3 * z 1 ∧ -(z 0 / 2) + Real.sqrt 3 / 2 * z 1 ≤ ρ ∧ z 0 ≤ ρ ∧ 0 ≤ z 0 + Real.sqrt 3 * z 1 := by
  have hs := sq3
  have hp := sq3_pos
  unfold Z2
  obtain ⟨f1, f2, f3⟩ := frame2_ok
  rw [mem_frImg_iff f1 f2 f3]
  simp only [trapCoords, Set.mem_setOf_eq, inner_eq, PiLp.sub_apply, pt_zero, pt_one]
  set s := Real.sqrt 3
  have a1 : s * s * z 1 = 3 * z 1 := by rw [hs]
  have a0 : s * s * z 0 = 3 * z 0 := by rw [hs]
  have ar : s * s * ρ = 3 * ρ := by rw [hs]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_⟩
    nlinarith
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_⟩
    nlinarith

theorem Z3_iff (ρ : ℝ) (hρ : 0 < ρ) (z : Plane) :
    z ∈ Z3 ρ ↔ z 0 ≤ 0 ∧ Real.sqrt 3 * z 1 ≤ -z 0 ∧ -(z 0 / 2) - Real.sqrt 3 / 2 * z 1 ≤ ρ ∧
      -(z 0 / 2) + Real.sqrt 3 / 2 * z 1 ≤ ρ := by
  have hs := sq3
  have hp := sq3_pos
  unfold Z3
  obtain ⟨f1, f2, f3⟩ := frame3_ok
  rw [mem_frImg_iff f1 f2 f3]
  simp only [trapCoords, Set.mem_setOf_eq, inner_eq, PiLp.sub_apply, pt_zero, pt_one]
  set s := Real.sqrt 3
  have a1 : s * s * z 1 = 3 * z 1 := by rw [hs]
  have a0 : s * s * z 0 = 3 * z 0 := by rw [hs]
  have ar : s * s * ρ = 3 * ρ := by rw [hs]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_⟩
    nlinarith
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_⟩
    nlinarith

end Erdos634.Draft.Wk56
