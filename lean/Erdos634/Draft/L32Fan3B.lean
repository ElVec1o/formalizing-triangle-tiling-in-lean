import Mathlib
import Erdos634.Draft.L32Fan3

/-!
# DCG 48 (2012) Remark 2.3, N = 3, part B: irregularity, angle injectivity

NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012), Remark 2.3, Lemma 3.2), Beeson-Zhang.  Formalization debt.
-/

namespace Erdos634.Draft.L32Fan3

open Erdos634.Geometry Erdos634.CertCoord Erdos634.AreaDet Erdos634.TilePlacement Erdos634.Draft.LaczFormal.RG
open Erdos634.Draft.LaczFormal.Thm21

theorem cornerAngle_eq_of_dist {p q r p' q' r' : Plane} (h1 : dist p q = dist p' q') (h2 : dist r q = dist r' q')
    (h3 : dist p r = dist p' r') (ha0 : 0 < dist p' q') (hb0 : 0 < dist r' q') :
    cornerAngle p q r = cornerAngle p' q' r' := by
  have hlaw :=
    EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle p' q' r'
  have hlaw2 :=
    EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle p q r
  rw [h1, h2, h3] at hlaw2
  have hc : Real.cos (cornerAngle p q r) = Real.cos (cornerAngle p' q' r') := by
    unfold cornerAngle
    have hab : 0 < dist p' q' * dist r' q' := mul_pos ha0 hb0
    have : 2 * (dist p' q' * dist r' q') * (Real.cos (EuclideanGeometry.angle (V := Plane) p q r)
        - Real.cos (EuclideanGeometry.angle (V := Plane) p' q' r')) = 0 := by nlinarith [hlaw, hlaw2]
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (by positivity)
    · linarith
  exact Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩ hc

theorem pts_dist_pos (T : Tri) {i j : Fin 3} (h : i ≠ j) : 0 < dist (T.pts i) (T.pts j) :=
  dist_pos.mpr (fun e => h (T.indep.injective e))

theorem angleAt_eq_of_dists (T U : Tri) (h01 : dist (T.pts 0) (T.pts 1) = dist (U.pts 0) (U.pts 1))
    (h12 : dist (T.pts 1) (T.pts 2) = dist (U.pts 1) (U.pts 2)) (h20 : dist (T.pts 2) (T.pts 0) = dist (U.pts 2) (U.pts 0))
    (j : Fin 3) : angleAt T j = angleAt U j := by
  have e10 : dist (T.pts 1) (T.pts 0) = dist (U.pts 1) (U.pts 0) := by rw [dist_comm, h01, dist_comm]
  have e21 : dist (T.pts 2) (T.pts 1) = dist (U.pts 2) (U.pts 1) := by rw [dist_comm, h12, dist_comm]
  have e02 : dist (T.pts 0) (T.pts 2) = dist (U.pts 0) (U.pts 2) := by rw [dist_comm, h20, dist_comm]
  fin_cases j
  · exact cornerAngle_eq_of_dist e10 h20 h12 (pts_dist_pos U (by decide)) (pts_dist_pos U (by decide))
  · exact cornerAngle_eq_of_dist e21 h01 h20 (pts_dist_pos U (by decide)) (pts_dist_pos U (by decide))
  · exact cornerAngle_eq_of_dist e02 h12 h01 (pts_dist_pos U (by decide)) (pts_dist_pos U (by decide))

theorem idxA (t : ℝ) (ht : 0 < t) :
    ∀ (i : Fin 2) (v : Fin 3), angleAt (dissection t ht).model ((fun _ => (1 : Equiv.Perm (Fin 3))) i v)
      = angleAt ((dissection t ht).tile i) v := by
  intro i v
  fin_cases i
  · rfl
  · exact angleAt_eq_of_dists _ _ (hd01 t ht 1).symm (hd12 t ht 1).symm (hd20 t ht 1).symm v

theorem irr (t : ℝ) (ht : 0 < t) : IrregularIdx (dissection t ht).toRegion (fun _ => 1) := by
  refine ⟨⟨mkPt (-1) 0, cntR_ne _ 0 1 ⟨0, ?_⟩ ?_⟩, ⟨mkPt (-1) 0, cntR_ne _ 0 2 ⟨0, ?_⟩ ?_⟩,
    ⟨mkPt 0 0, cntR_ne _ 1 2 ⟨0, ?_⟩ ?_⟩⟩
  · show (tile0 t ht).pts 0 = _; rw [tile0_pts]; rfl
  · intro i; fin_cases i
    · show (tile0 t ht).pts 1 ≠ _; rw [tile0_pts]; exact mk_ne (Or.inl (by norm_num))
    · show (tile1 t ht).pts 1 ≠ _; rw [tile1_pts]; exact mk_ne (Or.inl (by norm_num))
  · show (tile0 t ht).pts 0 = _; rw [tile0_pts]; rfl
  · intro i; fin_cases i
    · show (tile0 t ht).pts 2 ≠ _; rw [tile0_pts]; exact mk_ne (Or.inl (by norm_num))
    · show (tile1 t ht).pts 2 ≠ _; rw [tile1_pts]; exact mk_ne (Or.inl (by norm_num))
  · show (tile0 t ht).pts 1 = _; rw [tile0_pts]; rfl
  · intro i; fin_cases i
    · show (tile0 t ht).pts 2 ≠ _; rw [tile0_pts]; exact mk_ne (Or.inr ht.ne')
    · show (tile1 t ht).pts 2 ≠ _; rw [tile1_pts]; exact mk_ne (Or.inr ht.ne')

/-! ## The target angles -/

section tgt
variable (t : ℝ) (ht : 0 < t)
include ht

theorem target_dist_a : dist ((target t ht).pts 1) ((target t ht).pts 0) = 2 := by
  rw [target_pts]
  show dist (mkPt 1 0) (mkPt (-1) 0) = 2
  have h := dist_sq_mkPt 1 0 (-1) 0
  have h0 : (0:ℝ) ≤ dist (mkPt 1 0) (mkPt (-1) 0) := dist_nonneg
  nlinarith [h, h0]

theorem target_dist_b : dist ((target t ht).pts 2) ((target t ht).pts 0) = Real.sqrt (1 + t ^ 2) := by
  rw [target_pts]
  show dist (mkPt 0 t) (mkPt (-1) 0) = _
  have h := dist_sq_mkPt 0 t (-1) 0
  rw [← Real.sqrt_sq dist_nonneg, h]; congr 1; ring

theorem target_dist_c : dist ((target t ht).pts 1) ((target t ht).pts 2) = Real.sqrt (1 + t ^ 2) := by
  rw [target_pts]
  show dist (mkPt 1 0) (mkPt 0 t) = _
  have h := dist_sq_mkPt 1 0 0 t
  rw [← Real.sqrt_sq dist_nonneg, h]; congr 1; ring

/-- the base angle of the isosceles target (at `B`). -/
noncomputable def baseAngle : ℝ := angleAt (target t ht) 0

theorem cos_baseAngle : Real.cos (baseAngle t ht) * Real.sqrt (1 + t ^ 2) = 1 := by
  have hlaw := EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
    ((target t ht).pts 1) ((target t ht).pts 0) ((target t ht).pts 2)
  rw [target_dist_a, target_dist_b, target_dist_c] at hlaw
  have hs : Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) = 1 + t ^ 2 := Real.mul_self_sqrt (by positivity)
  have hb : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  unfold baseAngle angleAt cornerAngle
  simp only [zero_add]
  nlinarith [hlaw, hs]

theorem angle1_eq_angle0 : angleAt (target t ht) 1 = angleAt (target t ht) 0 := by
  have e : cornerAngle ((target t ht).pts 0) ((target t ht).pts 1) ((target t ht).pts 2)
      = cornerAngle ((target t ht).pts 1) ((target t ht).pts 0) ((target t ht).pts 2) := by
    refine cornerAngle_eq_of_dist ?_ ?_ ?_ ?_ ?_
    · rw [dist_comm]
    · rw [dist_comm ((target t ht).pts 2) ((target t ht).pts 1), target_dist_c, target_dist_b]
    · rw [dist_comm ((target t ht).pts 0) ((target t ht).pts 2), target_dist_b, target_dist_c]
    · rw [target_dist_a]; norm_num
    · rw [target_dist_b]; exact Real.sqrt_pos.mpr (by positivity)
  have e1 : angleAt (target t ht) 1 = cornerAngle ((target t ht).pts 0) ((target t ht).pts 1) ((target t ht).pts 2) := by
    show cornerAngle ((target t ht).pts (1 + 1)) ((target t ht).pts 1) ((target t ht).pts (1 + 2)) = _
    exact EuclideanGeometry.angle_comm (V := Plane) _ _ _
  rw [e1, e]; rfl

theorem angle2_eq : angleAt (target t ht) 2 = Real.pi - 2 * baseAngle t ht := by
  have this : angleAt (target t ht) 0 + angleAt (target t ht) 1 + angleAt (target t ht) 2 = Real.pi :=
    angleAt_sum_t (target t ht)
  have h1 := angle1_eq_angle0 t ht
  unfold baseAngle
  linarith

end tgt

theorem baseAngle_injective {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (h : baseAngle t ht = baseAngle s hs) : t = s := by
  have h1 := cos_baseAngle t ht
  have h2 := cos_baseAngle s hs
  rw [h] at h1
  have hb : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hb' : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hc : Real.cos (baseAngle s hs) ≠ 0 := by intro h0; rw [h0] at h2; simp at h2
  have e : Real.sqrt (1 + t ^ 2) = Real.sqrt (1 + s ^ 2) := by
    have := h1.trans h2.symm
    exact mul_left_cancel₀ hc this
  have e2 : 1 + t ^ 2 = 1 + s ^ 2 := by
    have := congrArg (fun x => x ^ 2) e
    simpa [Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1 + t ^ 2), Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1 + s ^ 2)] using this
  nlinarith [e2]


end Erdos634.Draft.L32Fan3
