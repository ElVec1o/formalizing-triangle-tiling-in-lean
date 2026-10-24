import Mathlib
import Erdos634.Draft.L32Fan4B

/-!
# DCG 48 (2012) Remark 2.3, N = 4, part C: angles, similarity invariant, continuum

NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012), Remark 2.3, Lemma 3.2), Beeson-Zhang.  Formalization debt.

The kite `K_b` (`b > 1`) has angles `pi/2` at `X`, equal angles `beta` at `P`, `P'`, and `q_b` at `Q`, with
`(1 + (b-1)^2)(1 - cos q_b) = 2`.  The similarity-invariant `J(K_b) = sum_i (angle_i - pi/2)^3` equals `(3/4)(q_b - pi/2)^3`, a
symmetric function of the multiset of angles, and is injective in `b`.
-/

namespace Erdos634.Draft.L32Fan4

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.CertCoord Erdos634.TilePlacement Erdos634.Draft.LaczFormal.Thm21
open Erdos634.Draft.LaczFormal.RG Erdos634.Draft.L32Fan3

variable (b : ℝ) (hb : 1 < b)
include hb

theorem v0 : (kite b hb).v 0 = mkPt 0 0 := rfl
theorem v1 : (kite b hb).v 1 = mkPt 1 1 := rfl
theorem v2 : (kite b hb).v 2 = mkPt 0 b := rfl
theorem v3 : (kite b hb).v 3 = mkPt (-1) 1 := rfl

theorem angle0 : (kite b hb).angle 0 = Real.pi / 2 := by
  have h : (kite b hb).angle 0 = cornerAngle ((kite b hb).v 3) ((kite b hb).v 0) ((kite b hb).v 1) := by
    unfold ConvPoly.angle; rfl
  rw [h, v0, v1, v3]
  unfold cornerAngle EuclideanGeometry.angle
  rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  simp [PiLp.inner_apply, Fin.sum_univ_two, mkPt_zero, mkPt_one]

theorem angle13 : (kite b hb).angle 1 = (kite b hb).angle 3 := by
  have h1 : (kite b hb).angle 1 = cornerAngle ((kite b hb).v 0) ((kite b hb).v 1) ((kite b hb).v 2) := by
    unfold ConvPoly.angle; rfl
  have h3 : (kite b hb).angle 3 = cornerAngle ((kite b hb).v 2) ((kite b hb).v 3) ((kite b hb).v 0) := by
    unfold ConvPoly.angle; rfl
  rw [h1, h3, v0, v1, v2, v3]
  have e : cornerAngle (mkPt 0 b) (mkPt (-1) 1) (mkPt 0 0) = cornerAngle (mkPt 0 0) (mkPt (-1) 1) (mkPt 0 b) :=
    EuclideanGeometry.angle_comm (V := Plane) _ _ _
  rw [e]
  refine cornerAngle_eq_of_dist ?_ ?_ rfl ?_ ?_
  · apply Erdos634.SssCongruent.dist_of_sq
    rw [dist_sq_mkPt, dist_sq_mkPt]; ring
  · apply Erdos634.SssCongruent.dist_of_sq
    rw [dist_sq_mkPt, dist_sq_mkPt]; ring
  · apply dist_pos.mpr; intro h; exact absurd (congrArg (fun p : Plane => p 0) h) (by simp [mkPt_zero])
  · apply dist_pos.mpr; intro h
    have := congrArg (fun p : Plane => p 1) h
    simp [mkPt_one] at this; linarith

/-- the angle at `Q`. -/
noncomputable def angleQ : ℝ := (kite b hb).angle 2

theorem cosQ : (1 + (b - 1) ^ 2) * (1 - Real.cos (angleQ b hb)) = 2 := by
  have h : (kite b hb).angle 2 = cornerAngle ((kite b hb).v 1) ((kite b hb).v 2) ((kite b hb).v 3) := by
    unfold ConvPoly.angle; rfl
  have hlaw := EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
    (mkPt 1 1) (mkPt 0 b) (mkPt (-1) 1)
  have e1 : dist (mkPt 1 1) (mkPt (-1) 1) = 2 := by
    have h := dist_sq_mkPt 1 1 (-1) 1
    have h0 : (0:ℝ) ≤ dist (mkPt 1 1) (mkPt (-1) 1) := dist_nonneg
    nlinarith [h, h0]
  have e2 : dist (mkPt (-1) 1) (mkPt 0 b) = dist (mkPt 1 1) (mkPt 0 b) := by
    apply Erdos634.SssCongruent.dist_of_sq
    rw [dist_sq_mkPt, dist_sq_mkPt]; ring
  have e3 : dist (mkPt 1 1) (mkPt 0 b) ^ 2 = 1 + (b - 1) ^ 2 := by
    rw [dist_sq_mkPt]; ring
  unfold angleQ
  rw [h, v1, v2, v3]
  unfold cornerAngle
  rw [e1, e2] at hlaw
  rw [← e3]
  nlinarith [hlaw]

omit hb in
theorem angleQ_injective {b b' : ℝ} (hb : 1 < b) (hb' : 1 < b') (h : angleQ b hb = angleQ b' hb') : b = b' := by
  have h1 := cosQ b hb
  have h2 := cosQ b' hb'
  rw [h] at h1
  have hc : 1 - Real.cos (angleQ b' hb') ≠ 0 := by
    intro h0; rw [h0] at h2; simp at h2
  have : 1 + (b - 1) ^ 2 = 1 + (b' - 1) ^ 2 := mul_right_cancel₀ hc (h1.trans h2.symm)
  nlinarith

omit hb in
/-- the similarity invariant: `J(P) = sum_i (angle_i - pi/2)^3`, a symmetric function of the multiset of angles. -/
noncomputable def J (b : ℝ) (hb : 1 < b) : ℝ := ∑ i : Fin 4, ((kite b hb).angle i - Real.pi / 2) ^ 3

theorem J_eq : J b hb = (3 / 4) * (angleQ b hb - Real.pi / 2) ^ 3 := by
  have hsum := poly_angle_sum (kite b hb)
  rw [Fin.sum_univ_four] at hsum
  have h0 := angle0 b hb
  have h13 := angle13 b hb
  unfold J
  rw [Fin.sum_univ_four, h0, ← h13]
  unfold angleQ
  have hb1 : (kite b hb).angle 1 = (3 * Real.pi / 2 - (kite b hb).angle 2) / 2 := by
    norm_num at hsum
    rw [h0, ← h13] at hsum
    linarith
  rw [hb1]
  ring

omit hb in
theorem J_injective : Function.Injective (fun b : Set.Ioi (1:ℝ) => J b.1 b.2) := by
  intro b b' h
  have h' : J b.1 b.2 = J b'.1 b'.2 := h
  rw [J_eq, J_eq] at h'
  have h2 : (angleQ b.1 b.2 - Real.pi / 2) ^ 3 = (angleQ b'.1 b'.2 - Real.pi / 2) ^ 3 := by linarith
  have h3 : angleQ b.1 b.2 - Real.pi / 2 = angleQ b'.1 b'.2 - Real.pi / 2 :=
    (Odd.strictMono_pow (by decide : Odd 3)).injective h2
  exact Subtype.ext (angleQ_injective b.2 b'.2 (by linarith))

open Cardinal in
/-- **DCG 48 (2012) Remark 2.3, case N = 4** (two tiles = N-2, as in the print): for every `b > 1` the strictly convex kite
`K_b` has an irregular tiling by two congruent (mirror) triangles; the angle invariant `J` is injective in `b`, so there are
continuum many non-similar such quadrilaterals. -/
theorem remark23_N4 :
    (∀ (b : ℝ) (hb : 1 < b), ∃ (T : PolyTiling 2 4) (idx : Fin 2 → Equiv.Perm (Fin 3)),
        (∀ i v, angleAt T.C.model (idx i v) = angleAt (T.C.tile i) v) ∧ IrregularIdx T.C idx) ∧
    Function.Injective (fun b : Set.Ioi (1:ℝ) => J b.1 b.2) ∧
    Cardinal.mk (Set.range (fun b : Set.Ioi (1:ℝ) => J b.1 b.2)) = Cardinal.continuum := by
  refine ⟨fun b hb => ⟨kitePT b hb, fun _ => 1, idxA b hb, irr b hb⟩, J_injective, ?_⟩
  rw [Cardinal.mk_range_eq _ J_injective]
  exact Cardinal.mk_Ioi_real 1

end Erdos634.Draft.L32Fan4

#print axioms Erdos634.Draft.L32Fan4.remark23_N4
