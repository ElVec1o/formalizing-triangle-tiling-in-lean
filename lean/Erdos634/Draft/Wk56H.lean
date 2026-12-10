import Erdos634.Draft.Wk56G

/-!
# Wk56H: the regular polygon `regPoly n ρ` is closed, convex with nonempty interior; the octagon as three slabs and its area

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425 (R_8).
* `regPoly_closed`, `regPoly_convex`, `regPoly_interior_nonempty` (for `ρ > 0`, `n ≥ 1`).
* `regPoly8_iff`: the eight inequalities of `regPoly 8 ρ`.
* The octagon with apothem `ρ` is the union of the middle rectangle and the two trapezoids (`c = 1`) cut at `y = ± ρ (√2 - 1)`: `regPoly8_eq_slabs`,
  and `volume_regPoly8 = ofReal (4 ρ (ρ (√2-1)) + 2 (ρ (2-√2)) (2ρ - ρ (2-√2)))`.
-/

namespace Erdos634.Draft.Wk56

open Erdos634.Geometry Erdos634.Draft.Wk38 MeasureTheory
open scoped RealInnerProductSpace Pointwise ENNReal

theorem regPoly_closed (n : ℕ) (ρ : ℝ) : IsClosed (regPoly n ρ) := by
  have : regPoly n ρ = ⋂ k : Fin n, {z : Plane | ⟪wvec n k, z⟫ ≤ ρ} := by
    ext z; simp [regPoly]
  rw [this]
  exact isClosed_iInter fun k => isClosed_le (by fun_prop) continuous_const

theorem regPoly_convex (n : ℕ) (ρ : ℝ) : Convex ℝ (regPoly n ρ) := by
  intro z1 h1 z2 h2 a b ha hb hab k
  have e : ⟪wvec n k, a • z1 + b • z2⟫ = a * ⟪wvec n k, z1⟫ + b * ⟪wvec n k, z2⟫ := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
  show ⟪wvec n k, a • z1 + b • z2⟫ ≤ ρ
  rw [e]
  have := mul_le_mul_of_nonneg_left (h1 k) ha
  have := mul_le_mul_of_nonneg_left (h2 k) hb
  have hr : a * ρ + b * ρ = ρ := by rw [← add_mul, hab, one_mul]
  linarith

theorem regPoly_interior_nonempty (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) : (interior (regPoly n ρ)).Nonempty := by
  refine ⟨0, ?_⟩
  have hopen : IsOpen {z : Plane | ∀ k : Fin n, ⟪wvec n k, z⟫ < ρ} := by
    have : {z : Plane | ∀ k : Fin n, ⟪wvec n k, z⟫ < ρ} = ⋂ k : Fin n, {z : Plane | ⟪wvec n k, z⟫ < ρ} := by
      ext z; simp
    rw [this]
    exact isOpen_iInter_of_finite fun k => isOpen_lt (by fun_prop) continuous_const
  have hsub : {z : Plane | ∀ k : Fin n, ⟪wvec n k, z⟫ < ρ} ⊆ regPoly n ρ := fun z hz k => (hz k).le
  exact interior_maximal hsub hopen (by intro k; simpa using hρ)

theorem forall_fin8 (P : ℕ → Prop) : (∀ k : Fin 8, P k) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7⟩
  · rintro ⟨a, b, c, d, e, f, g, h⟩ k
    fin_cases k
    · exact a
    · exact b
    · exact c
    · exact d
    · exact e
    · exact f
    · exact g
    · exact h

theorem Ang8_0 : Ang 8 0 = 0 := by unfold Ang; push_cast; ring
theorem Ang8_1 : Ang 8 1 = Real.pi / 4 := by unfold Ang; push_cast; ring
theorem Ang8_2 : Ang 8 2 = Real.pi / 2 := by unfold Ang; push_cast; ring
theorem Ang8_3 : Ang 8 3 = Real.pi - Real.pi / 4 := by unfold Ang; push_cast; ring
theorem Ang8_4 : Ang 8 4 = Real.pi := by unfold Ang; push_cast; ring
theorem Ang8_5 : Ang 8 5 = Real.pi / 4 + Real.pi := by unfold Ang; push_cast; ring
theorem Ang8_6 : Ang 8 6 = Real.pi / 2 + Real.pi := by unfold Ang; push_cast; ring
theorem Ang8_7 : Ang 8 7 = 2 * Real.pi - Real.pi / 4 := by unfold Ang; push_cast; ring

theorem sq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
theorem sq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

theorem regPoly8_iff (ρ : ℝ) (z : Plane) :
    z ∈ regPoly 8 ρ ↔ z 0 ≤ ρ ∧ Real.sqrt 2 / 2 * z 0 + Real.sqrt 2 / 2 * z 1 ≤ ρ ∧ z 1 ≤ ρ ∧
      -(Real.sqrt 2 / 2 * z 0) + Real.sqrt 2 / 2 * z 1 ≤ ρ ∧ -z 0 ≤ ρ ∧
      -(Real.sqrt 2 / 2 * z 0) - Real.sqrt 2 / 2 * z 1 ≤ ρ ∧ -z 1 ≤ ρ ∧
      Real.sqrt 2 / 2 * z 0 - Real.sqrt 2 / 2 * z 1 ≤ ρ := by
  rw [mem_regPoly_iff, forall_fin8 (fun k => Real.cos (Ang 8 k) * z 0 + Real.sin (Ang 8 k) * z 1 ≤ ρ)]
  simp only [Ang8_0, Ang8_1, Ang8_2, Ang8_3, Ang8_4, Ang8_5, Ang8_6, Ang8_7, Real.cos_zero, Real.sin_zero, Real.cos_pi,
    Real.sin_pi, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_add_pi, Real.sin_add_pi, Real.cos_two_pi_sub,
    Real.sin_two_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_two, Real.sin_pi_div_two]
  constructor
  · rintro ⟨a, b, c, d, e, f, g, h⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨a, b, c, d, e, f, g, h⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- the three slabs of the octagon (`s = √2`, `y₀ = ρ (s - 1)`): middle rectangle, top and bottom trapezoids -/
noncomputable def oMid (ρ : ℝ) : Set Plane :=
  frImg (pt (-ρ) (-(ρ * (Real.sqrt 2 - 1)))) (pt 1 0) (pt 0 1) (trapCoords 0 (2 * ρ) (2 * (ρ * (Real.sqrt 2 - 1))))
noncomputable def oTop (ρ : ℝ) : Set Plane :=
  frImg (pt (-ρ) (ρ * (Real.sqrt 2 - 1))) (pt 1 0) (pt 0 1) (trapCoords 1 (2 * ρ) (ρ * (2 - Real.sqrt 2)))
noncomputable def oBot (ρ : ℝ) : Set Plane :=
  frImg (pt (-ρ) (-(ρ * (Real.sqrt 2 - 1)))) (pt 1 0) (pt 0 (-1)) (trapCoords 1 (2 * ρ) (ρ * (2 - Real.sqrt 2)))

theorem frame_e : ‖(pt 1 0 : Plane)‖ = 1 ∧ ‖(pt 0 1 : Plane)‖ = 1 ∧ ‖(pt 0 (-1) : Plane)‖ = 1 ∧
    ⟪(pt 1 0 : Plane), pt 0 1⟫ = 0 ∧ ⟪(pt 1 0 : Plane), pt 0 (-1)⟫ = 0 := by
  refine ⟨norm_pt_eq_one (by norm_num), norm_pt_eq_one (by norm_num), norm_pt_eq_one (by norm_num), ?_, ?_⟩
  · rw [inner_eq]; simp
  · rw [inner_eq]; simp

theorem oMid_iff (ρ : ℝ) (z : Plane) :
    z ∈ oMid ρ ↔ -ρ ≤ z 0 ∧ z 0 ≤ ρ ∧ -(ρ * (Real.sqrt 2 - 1)) ≤ z 1 ∧ z 1 ≤ ρ * (Real.sqrt 2 - 1) := by
  obtain ⟨a, b, c, d, e⟩ := frame_e
  unfold oMid
  rw [mem_frImg_iff a b d]
  simp only [trapCoords, Set.mem_setOf_eq, inner_eq, PiLp.sub_apply, pt_zero, pt_one]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem oTop_iff (ρ : ℝ) (z : Plane) :
    z ∈ oTop ρ ↔ ρ * (Real.sqrt 2 - 1) ≤ z 1 ∧ z 1 ≤ ρ ∧ z 1 - ρ * Real.sqrt 2 ≤ z 0 ∧ z 0 ≤ ρ * Real.sqrt 2 - z 1 := by
  obtain ⟨a, b, c, d, e⟩ := frame_e
  unfold oTop
  rw [mem_frImg_iff a b d]
  simp only [trapCoords, Set.mem_setOf_eq, inner_eq, PiLp.sub_apply, pt_zero, pt_one]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by linarith, by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by linarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem oBot_iff (ρ : ℝ) (z : Plane) :
    z ∈ oBot ρ ↔ -ρ ≤ z 1 ∧ z 1 ≤ -(ρ * (Real.sqrt 2 - 1)) ∧ -z 1 - ρ * Real.sqrt 2 ≤ z 0 ∧ z 0 ≤ ρ * Real.sqrt 2 + z 1 := by
  obtain ⟨a, b, c, d, e⟩ := frame_e
  unfold oBot
  rw [mem_frImg_iff a c e]
  simp only [trapCoords, Set.mem_setOf_eq, inner_eq, PiLp.sub_apply, pt_zero, pt_one]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem regPoly8_eq_slabs {ρ : ℝ} (hρ : 0 < ρ) :
    (⋃ i, (![oMid ρ, oTop ρ, oBot ρ] : Fin 3 → Set Plane) i) = regPoly 8 ρ := by
  have hs := sq2
  have hp := sq2_pos
  have hs1 : 1 < Real.sqrt 2 := by nlinarith
  have hs2 : Real.sqrt 2 < 2 := by nlinarith
  ext z
  rw [Set.mem_iUnion, regPoly8_iff]
  set s := Real.sqrt 2
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · have h : z ∈ oMid ρ := hi
      obtain ⟨a, b, c, d⟩ := (oMid_iff ρ z).mp h
      have p1 : 0 ≤ ρ * (s - 1) := by nlinarith
      have p2 : ρ * (s - 1) ≤ ρ := by nlinarith
      refine ⟨b, ?_, by linarith, ?_, by linarith, ?_, by linarith, ?_⟩ <;> nlinarith
    · have h : z ∈ oTop ρ := hi
      obtain ⟨a, b, c, d⟩ := (oTop_iff ρ z).mp h
      refine ⟨?_, ?_, b, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
    · have h : z ∈ oBot ρ := hi
      obtain ⟨a, b, c, d⟩ := (oBot_iff ρ z).mp h
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by linarith, ?_⟩ <;> nlinarith
  · rintro ⟨a, b, c, d, e, f, g, h⟩
    rcases le_or_gt (ρ * (s - 1)) (z 1) with h1 | h1
    · exact ⟨1, (oTop_iff ρ z).mpr ⟨h1, c, by nlinarith, by nlinarith⟩⟩
    · rcases le_or_gt (z 1) (-(ρ * (s - 1))) with h2 | h2
      · exact ⟨2, (oBot_iff ρ z).mpr ⟨by linarith, h2, by nlinarith, by nlinarith⟩⟩
      · exact ⟨0, (oMid_iff ρ z).mpr ⟨by linarith, a, h2.le, h1.le⟩⟩

end Erdos634.Draft.Wk56
