import Mathlib
import Erdos634.Draft.Wk38Trap
import Erdos634.Draft.L32Fan3B
import Erdos634.CertCoord
import Erdos634.CertGeom

/-!
# Wk79A: frame similarities, triangles in frame coordinates (for DCG 19 Proposition 1)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich,
*Tilings of polygons with similar triangles, II*, Discrete Comput. Geom. 19 (1998) 411-425.

* `fr O u v s q = O + (s q₁) u + (s q₂) v` (`u, v` orthonormal): a similarity of ratio `s` (reflections allowed).
* `frTri`: the triangle on the images of three coordinate points with nonzero determinant; membership and containment lemmas.
* `angles_of_dists`: triangles with proportional sides (vertex correspondence `σ`) have the same angles.
-/

namespace Erdos634.Draft.Wk79

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.Wk38 Erdos634.CertCoord
open scoped RealInnerProductSpace

/-- the similarity `q ↦ O + s q₁ u + s q₂ v` -/
def fr (O u v : Plane) (s : ℝ) (q : ℝ × ℝ) : Plane := O + (s * q.1) • u + (s * q.2) • v

structure Frame where
  u : Plane
  v : Plane
  hu : ‖u‖ = 1
  hv : ‖v‖ = 1
  huv : ⟪u, v⟫ = 0

/-- squared distance in coordinates -/
def d2 (q r : ℝ × ℝ) : ℝ := (q.1 - r.1) ^ 2 + (q.2 - r.2) ^ 2

theorem d2_nonneg (q r : ℝ × ℝ) : 0 ≤ d2 q r := by unfold d2; positivity

theorem d2_comm (q r : ℝ × ℝ) : d2 q r = d2 r q := by unfold d2; ring

theorem inner_two (x y : Plane) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

theorem dist_fr (F : Frame) (O : Plane) {s : ℝ} (hs : 0 ≤ s) (q r : ℝ × ℝ) :
    dist (fr O F.u F.v s q) (fr O F.u F.v s r) = s * Real.sqrt (d2 q r) := by
  have e : fr O F.u F.v s q - fr O F.u F.v s r = (s * (q.1 - r.1)) • F.u + (s * (q.2 - r.2)) • F.v := by
    unfold fr
    module
  have h2 : ‖(s * (q.1 - r.1)) • F.u + (s * (q.2 - r.2)) • F.v‖ ^ 2 = s ^ 2 * d2 q r := by
    rw [norm_add_sq_real, norm_smul, norm_smul, F.hu, F.hv, real_inner_smul_left, real_inner_smul_right, F.huv]
    simp only [mul_one, mul_zero, Real.norm_eq_abs, sq_abs]
    unfold d2; ring
  rw [dist_eq_norm, e]
  have h3 : (s * Real.sqrt (d2 q r)) ^ 2 = s ^ 2 * d2 q r := by
    rw [mul_pow, Real.sq_sqrt (d2_nonneg _ _)]
  have h4 : 0 ≤ s * Real.sqrt (d2 q r) := mul_nonneg hs (Real.sqrt_nonneg _)
  exact (sq_eq_sq₀ (norm_nonneg _) h4).mp (h2.trans h3.symm)

/-- coordinate determinant of three coordinate points -/
def cdet (q0 q1 q2 : ℝ × ℝ) : ℝ := (q1.1 - q0.1) * (q2.2 - q0.2) - (q2.1 - q0.1) * (q1.2 - q0.2)

theorem frame_det_ne (F : Frame) : F.u 0 * F.v 1 - F.u 1 * F.v 0 ≠ 0 := by
  have h1 : F.u 0 * F.u 0 + F.u 1 * F.u 1 = 1 := by
    rw [← inner_two, real_inner_self_eq_norm_sq, F.hu, one_pow]
  have h2 : F.v 0 * F.v 0 + F.v 1 * F.v 1 = 1 := by
    rw [← inner_two, real_inner_self_eq_norm_sq, F.hv, one_pow]
  have h3 : F.u 0 * F.v 0 + F.u 1 * F.v 1 = 0 := by rw [← inner_two, F.huv]
  intro h
  have : (F.u 0 * F.v 1 - F.u 1 * F.v 0) ^ 2 = 1 := by
    have lag : (F.u 0 * F.v 1 - F.u 1 * F.v 0) ^ 2
        = (F.u 0 * F.u 0 + F.u 1 * F.u 1) * (F.v 0 * F.v 0 + F.v 1 * F.v 1)
          - (F.u 0 * F.v 0 + F.u 1 * F.v 1) ^ 2 := by ring
    rw [lag, h1, h2, h3]; ring
  rw [h] at this
  norm_num at this

theorem mkPt_self (p : Plane) : mkPt (p 0) (p 1) = p := by
  ext i; fin_cases i <;> simp

theorem fr_not_collinear (F : Frame) (O : Plane) {s : ℝ} (hs : s ≠ 0) (q0 q1 q2 : ℝ × ℝ) (h : cdet q0 q1 q2 ≠ 0) :
    ¬ Collinear ℝ ({fr O F.u F.v s q0, fr O F.u F.v s q1, fr O F.u F.v s q2} : Set Plane) := by
  have hd : det3 (fr O F.u F.v s q0 0) (fr O F.u F.v s q0 1) (fr O F.u F.v s q1 0) (fr O F.u F.v s q1 1)
      (fr O F.u F.v s q2 0) (fr O F.u F.v s q2 1) ≠ 0 := by
    have e : det3 (fr O F.u F.v s q0 0) (fr O F.u F.v s q0 1) (fr O F.u F.v s q1 0) (fr O F.u F.v s q1 1)
        (fr O F.u F.v s q2 0) (fr O F.u F.v s q2 1) = s ^ 2 * (F.u 0 * F.v 1 - F.u 1 * F.v 0) * cdet q0 q1 q2 := by
      unfold det3 fr cdet
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [e]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hs) (frame_det_ne F)) h
  have h1 := not_collinear_of_det hd
  rwa [mkPt_self, mkPt_self, mkPt_self] at h1

/-- the triangle on the images of three coordinate points -/
noncomputable def frTri (F : Frame) (O : Plane) {s : ℝ} (hs : s ≠ 0) (q : Fin 3 → ℝ × ℝ)
    (h : cdet (q 0) (q 1) (q 2) ≠ 0) : Tri where
  pts := fun j => fr O F.u F.v s (q j)
  indep := by
    have h1 := fr_not_collinear F O hs _ _ _ h
    have h2 := (affineIndependent_iff_not_collinear_of_ne (k := ℝ)
      (p := ![fr O F.u F.v s (q 0), fr O F.u F.v s (q 1), fr O F.u F.v s (q 2)])
      (show (0 : Fin 3) ≠ 1 by decide) (show (0 : Fin 3) ≠ 2 by decide) (show (1 : Fin 3) ≠ 2 by decide)).mpr h1
    have e : (fun j => fr O F.u F.v s (q j))
        = ![fr O F.u F.v s (q 0), fr O F.u F.v s (q 1), fr O F.u F.v s (q 2)] := by
      funext j; fin_cases j <;> rfl
    rw [e]; exact h2

@[simp] theorem frTri_pts (F : Frame) (O : Plane) {s : ℝ} (hs : s ≠ 0) (q : Fin 3 → ℝ × ℝ)
    (h : cdet (q 0) (q 1) (q 2) ≠ 0) (j : Fin 3) : (frTri F O hs q h).pts j = fr O F.u F.v s (q j) := rfl

theorem fr_combo (O u v : Plane) (s : ℝ) (q0 q1 q2 : ℝ × ℝ) (w0 w1 w2 : ℝ) (h : w0 + w1 + w2 = 1) :
    w0 • fr O u v s q0 + w1 • fr O u v s q1 + w2 • fr O u v s q2
      = fr O u v s (w0 * q0.1 + w1 * q1.1 + w2 * q2.1, w0 * q0.2 + w1 * q1.2 + w2 * q2.2) := by
  have hw : w2 = 1 - w0 - w1 := by linarith
  subst hw
  unfold fr
  module

/-- a barycentric combination of the coordinate vertices is a point of the triangle -/
theorem mem_frTri (F : Frame) (O : Plane) {s : ℝ} (hs : s ≠ 0) (q : Fin 3 → ℝ × ℝ)
    (h : cdet (q 0) (q 1) (q 2) ≠ 0) (z : ℝ × ℝ) (w0 w1 w2 : ℝ) (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2)
    (hsum : w0 + w1 + w2 = 1) (e1 : z.1 = w0 * (q 0).1 + w1 * (q 1).1 + w2 * (q 2).1)
    (e2 : z.2 = w0 * (q 0).2 + w1 * (q 1).2 + w2 * (q 2).2) :
    fr O F.u F.v s z ∈ (frTri F O hs q h).carrier := by
  refine Erdos634.CertGeom.mem_carrier_of_combo _ _ ![w0, w1, w2] (by simpa using hsum) ?_ ?_
  · intro k; fin_cases k <;> simpa
  · show fr O F.u F.v s z = w0 • fr O F.u F.v s (q 0) + w1 • fr O F.u F.v s (q 1) + w2 • fr O F.u F.v s (q 2)
    rw [fr_combo _ _ _ _ _ _ _ _ _ _ hsum, ← e1, ← e2]

theorem frTri_subset (F : Frame) (O : Plane) {s : ℝ} (hs : s ≠ 0) (q : Fin 3 → ℝ × ℝ)
    (h : cdet (q 0) (q 1) (q 2) ≠ 0) {S : Set Plane} (hS : Convex ℝ S) (hq : ∀ j, fr O F.u F.v s (q j) ∈ S) :
    (frTri F O hs q h).carrier ⊆ S := by
  refine convexHull_min ?_ hS
  rintro _ ⟨j, rfl⟩
  exact hq j

/-! ### Angles from proportional sides -/

theorem cornerAngle_smul {k : ℝ} (hk : 0 < k) (p q r : Plane) :
    cornerAngle (k • p) (k • q) (k • r) = cornerAngle p q r := by
  unfold cornerAngle EuclideanGeometry.angle
  simp only [vsub_eq_sub, ← smul_sub]
  rw [InnerProductGeometry.angle_smul_left_of_pos _ _ hk, InnerProductGeometry.angle_smul_right_of_pos _ _ hk]

theorem cornerAngle_comm' (p q r : Plane) : cornerAngle p q r = cornerAngle r q p :=
  EuclideanGeometry.angle_comm (V := Plane) p q r

theorem perm_succ (σ : Equiv.Perm (Fin 3)) (v : Fin 3) :
    (σ (v + 1) = σ v + 1 ∧ σ (v + 2) = σ v + 2) ∨ (σ (v + 1) = σ v + 2 ∧ σ (v + 2) = σ v + 1) := by
  revert σ v; decide

/-- triangles with proportional sides under the vertex correspondence `σ` have the same angles -/
theorem angles_of_dists (T M : Tri) (σ : Equiv.Perm (Fin 3)) {k : ℝ} (hk : 0 < k)
    (h : ∀ i j, dist (T.pts i) (T.pts j) = k * dist (M.pts (σ i)) (M.pts (σ j))) (v : Fin 3) :
    M.angleAt (σ v) = T.angleAt v := by
  have hsc : ∀ i j, dist (T.pts i) (T.pts j) = dist (k • M.pts (σ i)) (k • M.pts (σ j)) := by
    intro i j
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hk]
    exact h i j
  have hne : ∀ i j : Fin 3, i ≠ j → 0 < dist (k • M.pts (σ i)) (k • M.pts (σ j)) := by
    intro i j hij
    rw [← hsc]
    exact Erdos634.Draft.L32Fan3.pts_dist_pos T hij
  have a1 : ∀ x : Fin 3, x + 1 ≠ x := by decide
  have a2 : ∀ x : Fin 3, x + 2 ≠ x := by decide
  have key : T.angleAt v = cornerAngle (M.pts (σ (v + 1))) (M.pts (σ v)) (M.pts (σ (v + 2))) := by
    rw [← cornerAngle_smul hk (M.pts (σ (v + 1))) (M.pts (σ v)) (M.pts (σ (v + 2)))]
    exact Erdos634.Draft.L32Fan3.cornerAngle_eq_of_dist (hsc _ _) (hsc _ _) (hsc _ _)
      (hne _ _ (a1 v)) (hne _ _ (a2 v))
  rw [key]
  show cornerAngle (M.pts (σ v + 1)) (M.pts (σ v)) (M.pts (σ v + 2)) = _
  rcases perm_succ σ v with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2]
  · rw [e1, e2, cornerAngle_comm']

end Erdos634.Draft.Wk79
