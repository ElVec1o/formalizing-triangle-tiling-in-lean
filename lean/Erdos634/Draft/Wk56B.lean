import Erdos634.Draft.Wk56A

/-!
# Wk56B: plane coordinates, frames, and the case `n = 4` of DCG 19 Theorem 2 (R_4 is a square = one symmetric trapezoid)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Thm 2 ("R_4 is a symmetric trapezoid").
* `pt x y`, `inner_eq`, `norm_pt_eq_one`: coordinates.
* `frame_complete`: for an orthonormal pair `u, v` of the plane, `w = ⟪w,u⟫ u + ⟪w,v⟫ v`.
* `mem_frImg_iff`: `z ∈ frImg O u v R ↔ (⟪z - O, u⟫, ⟪z - O, v⟫) ∈ R` (orthonormal frame).
* `mem_regPoly_iff`: coordinates of `regPoly n ρ` (angle atom `Ang n k`).
* `SimTrapDec_single`; `thm2_n4`: `Thm2Stmt 4`.
-/

namespace Erdos634.Draft.Wk56

open Erdos634.Geometry Erdos634.Draft.Wk38
open scoped RealInnerProductSpace Pointwise

noncomputable def pt (x y : ℝ) : Plane := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

@[simp] theorem pt_zero (x y : ℝ) : pt x y 0 = x := by simp [pt]
@[simp] theorem pt_one (x y : ℝ) : pt x y 1 = y := by simp [pt]

theorem inner_eq (x y : Plane) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem norm_pt_eq_one {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) : ‖pt x y‖ = 1 := by
  have : ‖pt x y‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq]; simp; nlinarith
  nlinarith [norm_nonneg (pt x y)]

theorem wvec_zero (n k : ℕ) : wvec n k 0 = Real.cos (2 * Real.pi * k / n) := by simp [wvec]
theorem wvec_one (n k : ℕ) : wvec n k 1 = Real.sin (2 * Real.pi * k / n) := by simp [wvec]

/-- the angle `2πk/n` as an atom -/
noncomputable def Ang (n k : ℕ) : ℝ := 2 * Real.pi * k / n

theorem mem_regPoly_iff (n : ℕ) (ρ : ℝ) (z : Plane) :
    z ∈ regPoly n ρ ↔ ∀ k : Fin n, Real.cos (Ang n k) * z 0 + Real.sin (Ang n k) * z 1 ≤ ρ := by
  simp only [regPoly, Set.mem_setOf_eq, inner_eq, wvec_zero, wvec_one, Ang]

theorem orth_alg (a b c d : ℝ) (h1 : a ^ 2 + b ^ 2 = 1) (h2 : c ^ 2 + d ^ 2 = 1) (h3 : a * c + b * d = 0) :
    a ^ 2 + c ^ 2 = 1 ∧ a * b + c * d = 0 ∧ b ^ 2 + d ^ 2 = 1 := by
  have hD2 : (a * d - b * c) ^ 2 = 1 := by
    linear_combination (c ^ 2 + d ^ 2) * h1 + h2 - (a * c + b * d) * h3
  have hd : d = a * (a * d - b * c) := by linear_combination (-d) * h1 + b * h3
  have hc : c = -(b * (a * d - b * c)) := by linear_combination (-c) * h1 + a * h3
  have hP : a * b + c * d = 0 := by
    linear_combination (-(a * b)) * hD2 + d * hc - (b * (a * d - b * c)) * hd
  have e1 : c ^ 2 = b ^ 2 := by
    have : c ^ 2 = (b * (a * d - b * c)) ^ 2 := by rw [← neg_sq (b * (a * d - b * c)), ← hc]
    rw [this]; linear_combination b ^ 2 * hD2
  have e2 : d ^ 2 = a ^ 2 := by
    have : d ^ 2 = (a * (a * d - b * c)) ^ 2 := by rw [← hd]
    rw [this]; linear_combination a ^ 2 * hD2
  exact ⟨by linear_combination h1 + e1, hP, by linear_combination h1 + e2⟩

theorem frame_complete {u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (w : Plane) :
    w = ⟪w, u⟫ • u + ⟪w, v⟫ • v := by
  have h1 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have : ‖u‖ ^ 2 = 1 := by rw [hu]; norm_num
    rw [← real_inner_self_eq_norm_sq, inner_eq] at this; nlinarith
  have h2 : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have : ‖v‖ ^ 2 = 1 := by rw [hv]; norm_num
    rw [← real_inner_self_eq_norm_sq, inner_eq] at this; nlinarith
  have h3 : u 0 * v 0 + u 1 * v 1 = 0 := by rw [inner_eq] at huv; exact huv
  obtain ⟨q1, hP, q2⟩ := orth_alg (u 0) (u 1) (v 0) (v 1) h1 h2 h3
  ext i
  fin_cases i
  · simp only [inner_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    show w 0 = (w 0 * u 0 + w 1 * u 1) * u 0 + (w 0 * v 0 + w 1 * v 1) * v 0
    linear_combination (-(w 0)) * q1 - (w 1) * hP
  · simp only [inner_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    show w 1 = (w 0 * u 0 + w 1 * u 1) * u 1 + (w 0 * v 0 + w 1 * v 1) * v 1
    linear_combination (-(w 0)) * hP - (w 1) * q2

theorem mem_frImg_iff {O u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (R : Set (ℝ × ℝ)) (z : Plane) :
    z ∈ frImg O u v R ↔ (⟪z - O, u⟫, ⟪z - O, v⟫) ∈ R := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact huv
  constructor
  · rintro ⟨q, hq, rfl⟩
    have e0 : O + q.1 • u + q.2 • v - O = q.1 • u + q.2 • v := by abel
    have e1 : ⟪O + q.1 • u + q.2 • v - O, u⟫ = q.1 := by
      rw [e0]
      simp only [inner_add_left, inner_smul_left, huu, hvu, RCLike.conj_to_real]; ring
    have e2 : ⟪O + q.1 • u + q.2 • v - O, v⟫ = q.2 := by
      rw [e0]
      simp only [inner_add_left, inner_smul_left, hvv, huv, RCLike.conj_to_real]; ring
    rw [e1, e2]; exact hq
  · intro h
    refine ⟨(⟪z - O, u⟫, ⟪z - O, v⟫), h, ?_⟩
    have := frame_complete hu hv huv (z - O)
    simp only
    rw [add_assoc, ← this]; abel

theorem inner_frame_u {O u v : Plane} (hu : ‖u‖ = 1) (huv : ⟪u, v⟫ = 0) (x y : ℝ) :
    ⟪u, O + x • u + y • v⟫ = ⟪u, O⟫ + x := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  simp only [inner_add_right, inner_smul_right, huu, huv]; ring

theorem inner_frame_v {O u v : Plane} (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (x y : ℝ) :
    ⟪v, O + x • u + y • v⟫ = ⟪v, O⟫ + y := by
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact huv
  simp only [inner_add_right, inner_smul_right, hvv, hvu]; ring

theorem SimTrapDec_single {S : Set Plane} {c b h : ℝ} (hh : 0 < h) (hb : 0 < b) (ht : 0 < b - 2 * h * c)
    (hS : SimTrap c b h S) : SimTrapDec S := by
  refine ⟨c, b, h, {S}, hh, hb, ht, ?_, by simp, ?_⟩
  · intro T hT; rw [Finset.mem_singleton.mp hT]; exact hS
  · intro T hT T' hT' hne
    rw [Finset.mem_singleton.mp hT, Finset.mem_singleton.mp hT'] at hne
    exact absurd rfl hne

theorem forall_fin4 (P : ℕ → Prop) : (∀ k : Fin 4, P k) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨a, b, c, d⟩ k
    fin_cases k
    · exact a
    · exact b
    · exact c
    · exact d

/-! ### n = 4 -/

theorem Ang4_1 : Ang 4 1 = Real.pi / 2 := by unfold Ang; push_cast; ring
theorem Ang4_2 : Ang 4 2 = Real.pi := by unfold Ang; push_cast; ring
theorem Ang4_3 : Ang 4 3 = Real.pi / 2 + Real.pi := by unfold Ang; push_cast; ring
theorem Ang4_0 : Ang 4 0 = 0 := by unfold Ang; push_cast; ring

theorem regPoly4_iff (ρ : ℝ) (z : Plane) :
    z ∈ regPoly 4 ρ ↔ z 0 ≤ ρ ∧ z 1 ≤ ρ ∧ -z 0 ≤ ρ ∧ -z 1 ≤ ρ := by
  rw [mem_regPoly_iff, forall_fin4 (fun k => Real.cos (Ang 4 k) * z 0 + Real.sin (Ang 4 k) * z 1 ≤ ρ)]
  simp only [Ang4_0, Ang4_1, Ang4_2, Ang4_3, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi,
    Real.cos_add_pi, Real.sin_add_pi]
  constructor
  · rintro ⟨a, b, c, d⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨a, b, c, d⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem regPoly4_eq (ρ : ℝ) :
    regPoly 4 ρ = frImg (pt (-ρ) (-ρ)) (pt 1 0) (pt 0 1) (trapCoords 0 (2 * ρ) (2 * ρ)) := by
  ext z
  rw [mem_frImg_iff (by apply norm_pt_eq_one; norm_num) (by apply norm_pt_eq_one; norm_num)
    (by rw [inner_eq]; simp), regPoly4_iff]
  simp only [trapCoords, Set.mem_setOf_eq, inner_eq, PiLp.sub_apply, pt_zero, pt_one]
  constructor
  · rintro ⟨a, b, c, d⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨a, b, c, d⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem thm2_n4 : Thm2Stmt 4 := by
  intro ρ hρ
  refine SimTrapDec_single (c := 0) (b := 1) (h := 1) one_pos one_pos (by norm_num) ?_
  refine ⟨pt (-ρ) (-ρ), pt 1 0, pt 0 1, 2 * ρ, by positivity, ?_, ?_, ?_, ?_⟩
  · apply norm_pt_eq_one; norm_num
  · apply norm_pt_eq_one; norm_num
  · rw [inner_eq]; simp
  · rw [regPoly4_eq]; simp only [mul_one]

end Erdos634.Draft.Wk56
