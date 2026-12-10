import Mathlib
import Erdos634.Draft.Wk56E

/-!
# Wk57C: DCG 19 Theorem 2, `n = 5`: the constants `cos 72, sin 72`, the five edge normals, the generic piece (2026-11-26)

NOTE, UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Thm 2 (case `n = 5`; "the same radial scheme as `n = 3`").
The print's `n = 5` details were NOT consulted: the construction below is OURS (the five rays from the centre parallel to the five sides, as in the
formalized `n = 3`, cut the pentagon into five congruent symmetric trapezoids with model `(c, b, h) = (c0/s0, 1/s0, 1)`, `c0 = cos 72`, `s0 = sin 72`).

* `c0`, `s0`: `cos (2π/5)`, `sin (2π/5)`; `c0_val : c0 = (√5 - 1)/4`, `F1 : 4 c0² + 2 c0 - 1 = 0`.
* `wF : Fin 5 → Plane`: the five unit edge normals (explicit coordinates), `wvec_eq_wF : wvec 5 k = wF k`.
* `wF_norm`, `wF_inner` (`⟪w k, w (k+1)⟫ = c0`), `wF_rec` (`w (k+2) + w k = 2 c0 w (k+1)`), `wF_sum` (sum zero), `regPoly5_iff`.
* `Pc ρ a b`: the piece, `frImg 0 u a (trapCoords (c0/s0) (ρ (1/s0)) (ρ 1))` with `u = (c0 a - b)/s0`; `Pc_iff` (membership), `Pc_simtrap`.
-/

namespace Erdos634.Draft.Wk57C

open Erdos634.Geometry Erdos634.Draft.Wk38 Erdos634.Draft.Wk56
open scoped RealInnerProductSpace

noncomputable def c0 : ℝ := Real.cos (2 * Real.pi / 5)
noncomputable def s0 : ℝ := Real.sin (2 * Real.pi / 5)

theorem c0_val : c0 = (Real.sqrt 5 - 1) / 4 := by
  unfold c0
  have h : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
  rw [h, Real.cos_two_mul, Real.cos_pi_div_five]
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  linear_combination (1 / 8) * this

theorem F1 : 4 * c0 ^ 2 + 2 * c0 - 1 = 0 := by
  rw [c0_val]
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  linear_combination (1 / 4) * this

theorem c0_pos : 0 < c0 := by
  rw [c0_val]
  have h5 : (1 : ℝ) < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem c0_lt_half : c0 < 1 / 2 := by
  have := F1
  nlinarith [c0_pos]

theorem s0_pos : 0 < s0 := by
  unfold s0
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · linarith [Real.pi_pos]

theorem hs0 : s0 ^ 2 + c0 ^ 2 = 1 := Real.sin_sq_add_cos_sq _

/-- `cos 144 = -c0 - 1/2`, `sin 144 = 2 s0 c0` -/
theorem cos2 : Real.cos (2 * Real.pi * (2 : ℕ) / 5) = -c0 - 1 / 2 := by
  have h : 2 * Real.pi * (2 : ℕ) / 5 = 2 * (2 * Real.pi / 5) := by push_cast; ring
  rw [h, Real.cos_two_mul]
  change 2 * c0 ^ 2 - 1 = _
  linear_combination (1 / 2) * F1

theorem sin2 : Real.sin (2 * Real.pi * (2 : ℕ) / 5) = 2 * s0 * c0 := by
  have h : 2 * Real.pi * (2 : ℕ) / 5 = 2 * (2 * Real.pi / 5) := by push_cast; ring
  rw [h, Real.sin_two_mul]
  rfl

theorem cos3 : Real.cos (2 * Real.pi * (3 : ℕ) / 5) = -c0 - 1 / 2 := by
  have h : 2 * Real.pi * (3 : ℕ) / 5 = 2 * Real.pi - 2 * (2 * Real.pi / 5) := by push_cast; ring
  rw [h, Real.cos_two_pi_sub, Real.cos_two_mul]
  change 2 * c0 ^ 2 - 1 = _
  linear_combination (1 / 2) * F1

theorem sin3 : Real.sin (2 * Real.pi * (3 : ℕ) / 5) = -(2 * s0 * c0) := by
  have h : 2 * Real.pi * (3 : ℕ) / 5 = 2 * Real.pi - 2 * (2 * Real.pi / 5) := by push_cast; ring
  rw [h, Real.sin_two_pi_sub, Real.sin_two_mul]
  rfl

theorem cos4 : Real.cos (2 * Real.pi * (4 : ℕ) / 5) = c0 := by
  have h : 2 * Real.pi * (4 : ℕ) / 5 = 2 * Real.pi - 2 * Real.pi / 5 := by push_cast; ring
  rw [h, Real.cos_two_pi_sub]
  rfl

theorem sin4 : Real.sin (2 * Real.pi * (4 : ℕ) / 5) = -s0 := by
  have h : 2 * Real.pi * (4 : ℕ) / 5 = 2 * Real.pi - 2 * Real.pi / 5 := by push_cast; ring
  rw [h, Real.sin_two_pi_sub]
  rfl

/-- the five unit edge normals of the regular pentagon, explicit -/
noncomputable def wF : Fin 5 → Plane :=
  ![pt 1 0, pt c0 s0, pt (-c0 - 1 / 2) (2 * s0 * c0), pt (-c0 - 1 / 2) (-(2 * s0 * c0)), pt c0 (-s0)]

theorem wvec_eq_wF (k : Fin 5) : wvec 5 k = wF k := by
  fin_cases k
  · show wvec 5 0 = pt 1 0
    simp [wvec, pt]
  · show wvec 5 1 = pt c0 s0
    simp [wvec, pt, c0, s0]
  · show wvec 5 2 = pt (-c0 - 1 / 2) (2 * s0 * c0)
    have := cos2; have := sin2
    simp only [wvec, pt] at *
    rw [← cos2, ← sin2]
    simp
  · show wvec 5 3 = pt (-c0 - 1 / 2) (-(2 * s0 * c0))
    simp only [wvec, pt] at *
    rw [← cos3, ← sin3]
    simp
  · show wvec 5 4 = pt c0 (-s0)
    simp only [wvec, pt] at *
    rw [← cos4, ← sin4]
    simp

theorem regPoly5_eq (ρ : ℝ) : regPoly 5 ρ = {z | ∀ k : Fin 5, ⟪wF k, z⟫ ≤ ρ} := by
  ext z
  simp only [regPoly, Set.mem_setOf_eq, wvec_eq_wF]

theorem wF_norm (k : Fin 5) : ‖wF k‖ = 1 := by
  have F := F1
  have H := hs0
  fin_cases k
  · show ‖pt 1 0‖ = 1
    apply norm_pt_eq_one; norm_num
  · show ‖pt c0 s0‖ = 1
    apply norm_pt_eq_one; linarith
  · show ‖pt (-c0 - 1 / 2) (2 * s0 * c0)‖ = 1
    apply norm_pt_eq_one; nlinarith
  · show ‖pt (-c0 - 1 / 2) (-(2 * s0 * c0))‖ = 1
    apply norm_pt_eq_one; nlinarith
  · show ‖pt c0 (-s0)‖ = 1
    apply norm_pt_eq_one; nlinarith

theorem wF_inner (k : Fin 5) : ⟪wF k, wF (k + 1)⟫ = c0 := by
  have F := F1
  have H := hs0
  have Fc : c0 * (4 * c0 ^ 2 + 2 * c0 - 1) = 0 := by rw [F]; ring
  have Fs : s0 * (4 * c0 ^ 2 + 2 * c0 - 1) = 0 := by rw [F]; ring
  fin_cases k
  · show ⟪pt 1 0, pt c0 s0⟫ = c0
    rw [inner_eq]; simp
  · show ⟪pt c0 s0, pt (-c0 - 1 / 2) (2 * s0 * c0)⟫ = c0
    rw [inner_eq]; simp only [pt_zero, pt_one]; nlinarith
  · show ⟪pt (-c0 - 1 / 2) (2 * s0 * c0), pt (-c0 - 1 / 2) (-(2 * s0 * c0))⟫ = c0
    rw [inner_eq]; simp only [pt_zero, pt_one]; nlinarith
  · show ⟪pt (-c0 - 1 / 2) (-(2 * s0 * c0)), pt c0 (-s0)⟫ = c0
    rw [inner_eq]; simp only [pt_zero, pt_one]; nlinarith
  · show ⟪pt c0 (-s0), pt 1 0⟫ = c0
    rw [inner_eq]; simp

theorem wF_rec (k : Fin 5) : wF (k + 2) + wF k = (2 * c0) • wF (k + 1) := by
  have F := F1
  have H := hs0
  have Fc : c0 * (4 * c0 ^ 2 + 2 * c0 - 1) = 0 := by rw [F]; ring
  have Fs : s0 * (4 * c0 ^ 2 + 2 * c0 - 1) = 0 := by rw [F]; ring
  fin_cases k
  all_goals
    ext i; fin_cases i
    all_goals
      simp [wF, pt_zero, pt_one, pt]
      try (first | ring1 | nlinarith)

theorem wF_sum : ∑ k : Fin 5, wF k = 0 := by
  rw [Fin.sum_univ_five]
  ext i; fin_cases i
  · simp [wF, pt]; linarith
  · simp [wF, pt]

/-- the vector `u = (c0 a - b)/s0` completing `a` to an orthonormal frame -/
noncomputable def uvec (a b : Plane) : Plane := s0⁻¹ • (c0 • a - b)

/-- the piece between the rays `a ⟂`-parallel...: frame at `0`, base direction `u`, height direction `a` -/
noncomputable def Pc (ρ : ℝ) (a b : Plane) : Set Plane :=
  frImg 0 (uvec a b) a (trapCoords (c0 / s0) (ρ * (1 / s0)) (ρ * 1))

theorem uvec_frame {a b : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = c0) :
    ‖uvec a b‖ = 1 ∧ ⟪uvec a b, a⟫ = 0 := by
  have haa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hbb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have hba : ⟪b, a⟫ = c0 := by rw [real_inner_comm]; exact hab
  have hsp := s0_pos
  have H := hs0
  constructor
  · have h2 : ⟪uvec a b, uvec a b⟫ = 1 := by
      unfold uvec
      simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, haa, hbb, hab, hba,
        RCLike.conj_to_real]
      field_simp
      nlinarith
    rw [real_inner_self_eq_norm_sq] at h2
    nlinarith [norm_nonneg (uvec a b)]
  · unfold uvec
    simp only [inner_smul_left, inner_sub_left, haa, hba, RCLike.conj_to_real, inner_smul_left]
    ring

theorem Pc_iff {a b : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = c0) (ρ : ℝ) (z : Plane) :
    z ∈ Pc ρ a b ↔ 0 ≤ ⟪a, z⟫ ∧ ⟪a, z⟫ ≤ ρ ∧ ⟪b, z⟫ ≤ 0 ∧ 2 * c0 * ⟪a, z⟫ - ⟪b, z⟫ ≤ ρ := by
  obtain ⟨hu, hua⟩ := uvec_frame ha hb hab
  have hsp := s0_pos
  unfold Pc
  rw [mem_frImg_iff hu ha hua]
  have hx : ⟪z - 0, uvec a b⟫ = s0⁻¹ * (c0 * ⟪a, z⟫ - ⟪b, z⟫) := by
    unfold uvec
    rw [sub_zero, real_inner_comm, inner_smul_left]
    simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  have hy : ⟪z - 0, a⟫ = ⟪a, z⟫ := by rw [sub_zero, real_inner_comm]
  simp only [trapCoords, Set.mem_setOf_eq, hx, hy]
  set y := ⟪a, z⟫
  set w := ⟪b, z⟫
  have e1 : y * (c0 / s0) = s0⁻¹ * (c0 * y) := by field_simp
  have e2 : ρ * (1 / s0) - s0⁻¹ * (c0 * y) = s0⁻¹ * (ρ - c0 * y) := by field_simp
  rw [e1, e2, mul_le_mul_iff_of_pos_left (inv_pos.2 hsp), mul_le_mul_iff_of_pos_left (inv_pos.2 hsp)]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by linarith, by linarith, by linarith⟩

theorem Pc_simtrap {a b : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = c0) {ρ : ℝ} (hρ : 0 < ρ) :
    SimTrap (c0 / s0) (1 / s0) 1 (Pc ρ a b) := by
  obtain ⟨hu, hua⟩ := uvec_frame ha hb hab
  exact ⟨0, uvec a b, a, ρ, hρ, hu, ha, hua, rfl⟩

end Erdos634.Draft.Wk57C
