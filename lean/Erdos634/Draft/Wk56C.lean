import Erdos634.Draft.Wk56B

/-!
# Wk56C: DCG 19 Theorem 2, case `n = 6`: the regular hexagon is two congruent symmetric trapezoids

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Thm 2 ("`R_6` is the union of two congruent trapezoids: join two opposite vertices").
With `s = √3` and apothem `ρ` the hexagon `regPoly 6 ρ` (vertices `(0, ±2ρ/s)`, `(±ρ, ±ρ/s)`) is cut by the line `x = 0` through two opposite vertices into
the right half `frImg (0,-R) (0,1) (1,0) (trapCoords (s/3) (4ρ s/3) ρ)` and the left half (frame `(0,1), (-1,0)`), `R = 2ρ s/3`.
-/

namespace Erdos634.Draft.Wk56

open Erdos634.Geometry Erdos634.Draft.Wk38
open scoped RealInnerProductSpace Pointwise

theorem forall_fin6 (P : ℕ → Prop) : (∀ k : Fin 6, P k) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩
  · rintro ⟨a, b, c, d, e, f⟩ k
    fin_cases k
    · exact a
    · exact b
    · exact c
    · exact d
    · exact e
    · exact f

theorem sq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
theorem sq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

theorem Ang6_0 : Ang 6 0 = 0 := by unfold Ang; push_cast; ring
theorem Ang6_1 : Ang 6 1 = Real.pi / 3 := by unfold Ang; push_cast; ring
theorem Ang6_2 : Ang 6 2 = Real.pi - Real.pi / 3 := by unfold Ang; push_cast; ring
theorem Ang6_3 : Ang 6 3 = Real.pi := by unfold Ang; push_cast; ring
theorem Ang6_4 : Ang 6 4 = Real.pi / 3 + Real.pi := by unfold Ang; push_cast; ring
theorem Ang6_5 : Ang 6 5 = 2 * Real.pi - Real.pi / 3 := by unfold Ang; push_cast; ring

theorem regPoly6_iff (ρ : ℝ) (z : Plane) :
    z ∈ regPoly 6 ρ ↔ z 0 ≤ ρ ∧ z 0 / 2 + Real.sqrt 3 / 2 * z 1 ≤ ρ ∧ -(z 0 / 2) + Real.sqrt 3 / 2 * z 1 ≤ ρ ∧
      -z 0 ≤ ρ ∧ -(z 0 / 2) - Real.sqrt 3 / 2 * z 1 ≤ ρ ∧ z 0 / 2 - Real.sqrt 3 / 2 * z 1 ≤ ρ := by
  rw [mem_regPoly_iff, forall_fin6 (fun k => Real.cos (Ang 6 k) * z 0 + Real.sin (Ang 6 k) * z 1 ≤ ρ)]
  simp only [Ang6_0, Ang6_1, Ang6_2, Ang6_3, Ang6_4, Ang6_5, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_add_pi, Real.sin_add_pi, Real.cos_two_pi_sub, Real.sin_two_pi_sub,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  constructor
  · rintro ⟨a, b, c, d, e, f⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨a, b, c, d, e, f⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- the two halves, in frame coordinates -/
theorem hexR_iff (ρ : ℝ) (hρ : 0 < ρ) (z : Plane) :
    z ∈ frImg (pt 0 (-(2 * ρ * Real.sqrt 3 / 3))) (pt 0 1) (pt 1 0)
        (trapCoords (Real.sqrt 3 / 3) (ρ * (4 * Real.sqrt 3 / 3)) (ρ * 1)) ↔
      (0 ≤ z 0 ∧ z 0 ≤ ρ ∧ z 0 / 2 + Real.sqrt 3 / 2 * z 1 ≤ ρ ∧ z 0 / 2 - Real.sqrt 3 / 2 * z 1 ≤ ρ) := by
  have hs := sq3
  have hp := sq3_pos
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
    · -- upper right edge
      have : s * (2 * ρ - (z 0 + s * z 1)) ≥ 0 := by nlinarith
      nlinarith
    · nlinarith
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · nlinarith
    · nlinarith

theorem hexL_iff (ρ : ℝ) (hρ : 0 < ρ) (z : Plane) :
    z ∈ frImg (pt 0 (-(2 * ρ * Real.sqrt 3 / 3))) (pt 0 1) (pt (-1) 0)
        (trapCoords (Real.sqrt 3 / 3) (ρ * (4 * Real.sqrt 3 / 3)) (ρ * 1)) ↔
      (z 0 ≤ 0 ∧ -z 0 ≤ ρ ∧ -(z 0 / 2) + Real.sqrt 3 / 2 * z 1 ≤ ρ ∧ -(z 0 / 2) - Real.sqrt 3 / 2 * z 1 ≤ ρ) := by
  have hs := sq3
  have hp := sq3_pos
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

theorem SimTrapDec_pair {A B : Set Plane} {c b h : ℝ} (hh : 0 < h) (hb : 0 < b) (ht : 0 < b - 2 * h * c)
    (hA : SimTrap c b h A) (hB : SimTrap c b h B) (hd : Disjoint (interior A) (interior B)) :
    SimTrapDec (A ∪ B) := by
  classical
  refine ⟨c, b, h, {A, B}, hh, hb, ht, ?_, ?_, ?_⟩
  · intro T hT
    rcases Finset.mem_insert.mp hT with rfl | hT
    · exact hA
    · rw [Finset.mem_singleton.mp hT]; exact hB
  · ext z; simp
  · intro T hT T' hT' hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT hT'
    rcases hT with rfl | rfl <;> rcases hT' with rfl | rfl
    · exact absurd rfl hne
    · exact hd
    · exact hd.symm
    · exact absurd rfl hne

theorem thm2_n6 : Thm2Stmt 6 := by
  intro ρ hρ
  have hs := sq3
  have hp := sq3_pos
  set s := Real.sqrt 3
  have hu : ‖pt 0 1‖ = 1 := by apply norm_pt_eq_one; norm_num
  have hv : ‖pt 1 0‖ = 1 := by apply norm_pt_eq_one; norm_num
  have hv' : ‖pt (-1) 0‖ = 1 := by apply norm_pt_eq_one; norm_num
  have huv : ⟪pt 0 1, pt 1 0⟫ = 0 := by rw [inner_eq]; simp
  have huv' : ⟪pt 0 1, pt (-1) 0⟫ = 0 := by rw [inner_eq]; simp
  have hR : SimTrap (s / 3) (4 * s / 3) 1
      (frImg (pt 0 (-(2 * ρ * s / 3))) (pt 0 1) (pt 1 0) (trapCoords (s / 3) (ρ * (4 * s / 3)) (ρ * 1))) :=
    ⟨_, _, _, ρ, hρ, hu, hv, huv, rfl⟩
  have hL : SimTrap (s / 3) (4 * s / 3) 1
      (frImg (pt 0 (-(2 * ρ * s / 3))) (pt 0 1) (pt (-1) 0) (trapCoords (s / 3) (ρ * (4 * s / 3)) (ρ * 1))) :=
    ⟨_, _, _, ρ, hρ, hu, hv', huv', rfl⟩
  have hm : (pt 1 0 : Plane) ≠ 0 := by
    intro h; have := congrArg (fun w : Plane => w 0) h; simp at this
  have hdis : Disjoint (interior (frImg (pt 0 (-(2 * ρ * s / 3))) (pt 0 1) (pt 1 0) (trapCoords (s / 3) (ρ * (4 * s / 3)) (ρ * 1))))
      (interior (frImg (pt 0 (-(2 * ρ * s / 3))) (pt 0 1) (pt (-1) 0) (trapCoords (s / 3) (ρ * (4 * s / 3)) (ρ * 1)))) := by
    refine (disjoint_interior_of_halfplanes (m := pt 1 0) hm (r := 0) ?_ ?_).symm
    · intro z hz
      have := (hexL_iff ρ hρ z).mp hz
      simp only [Set.mem_setOf_eq, inner_eq, pt_zero, pt_one]; linarith [this.1]
    · intro z hz
      have := (hexR_iff ρ hρ z).mp hz
      simp only [Set.mem_setOf_eq, inner_eq, pt_zero, pt_one]; linarith [this.1]
  have hset : regPoly 6 ρ = frImg (pt 0 (-(2 * ρ * s / 3))) (pt 0 1) (pt 1 0) (trapCoords (s / 3) (ρ * (4 * s / 3)) (ρ * 1)) ∪
      frImg (pt 0 (-(2 * ρ * s / 3))) (pt 0 1) (pt (-1) 0) (trapCoords (s / 3) (ρ * (4 * s / 3)) (ρ * 1)) := by
    ext z
    rw [Set.mem_union, hexR_iff ρ hρ, hexL_iff ρ hρ, regPoly6_iff]
    constructor
    · rintro ⟨a, b, c, d, e, f⟩
      rcases le_total 0 (z 0) with h | h
      · exact Or.inl ⟨h, a, b, f⟩
      · exact Or.inr ⟨h, d, c, e⟩
    · rintro (⟨a, b, c, d⟩ | ⟨a, b, c, d⟩)
      · refine ⟨b, c, ?_, by linarith, ?_, d⟩ <;> linarith
      · refine ⟨by linarith, ?_, c, b, d, ?_⟩ <;> linarith
  rw [hset]
  exact SimTrapDec_pair one_pos (by positivity) (by nlinarith) hR hL hdis

end Erdos634.Draft.Wk56
