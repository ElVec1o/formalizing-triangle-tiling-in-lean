import Erdos634.Draft.Wk35FanB
import Erdos634.Draft.Wk35FanD
import Erdos634.Draft.LaczFormalBase

/-!
# Wk35FanE: angles of the fan tile, the fan dissection of a regular polygon, regularity

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012), Theorem 2.1 (vii) and its existence proof, p. 335).
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.CertGeom Erdos634.Draft.LaczFormal.Thm21 Erdos634.RegionDissection
  Erdos634.TilePlacement

namespace Erdos634.Draft.Wk35

variable (M : ℕ) (o0 o1 w0 w1 : ℝ)

theorem dist_V_o (k : ℕ) : dist (mkPt (FX M o0 w0 w1 k) (FY M o1 w0 w1 k)) (mkPt o0 o1) = Real.sqrt (w0 ^ 2 + w1 ^ 2) := by
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_mkPt, norm_F]

theorem dist_V_V (k : ℕ) : dist (mkPt (FX M o0 w0 w1 k) (FY M o1 w0 w1 k)) (mkPt (FX M o0 w0 w1 (k + 1)) (FY M o1 w0 w1 (k + 1))) ^ 2
    = 2 * (w0 ^ 2 + w1 ^ 2) * (1 - Real.cos (dd M)) := by
  rw [dist_sq_mkPt]
  have a1 := sqd_F M o0 o1 w0 w1 k (k + 1)
  have e1 : ((k + 1 : ℕ) : ℝ) * dd M - k * dd M = dd M := by push_cast; ring
  rw [e1] at a1; exact a1

/-- **The angles of a fan tile**: `γ = 2π/M` at the centre, `α = β = π/2 - π/M` at the polygon vertices. -/
theorem fanTile_angles (hM : 3 ≤ M) (hw : 0 < w0 ^ 2 + w1 ^ 2) (k : ℕ) :
    angleAt (fanTile M o0 o1 w0 w1 hM hw k) 2 = dd M ∧
    angleAt (fanTile M o0 o1 w0 w1 hM hw k) 0 = Real.pi / 2 - Real.pi / M ∧
    angleAt (fanTile M o0 o1 w0 w1 hM hw k) 1 = Real.pi / 2 - Real.pi / M := by
  have hM0 : 0 < M := by omega
  have hdpos := dd_pos M hM0
  have hdpi := dd_le_pi M hM
  have hp : (fanTile M o0 o1 w0 w1 hM hw k).pts =
      ![mkPt (FX M o0 w0 w1 k) (FY M o1 w0 w1 k), mkPt (FX M o0 w0 w1 (k + 1)) (FY M o1 w0 w1 (k + 1)), mkPt o0 o1] := rfl
  set A := mkPt (FX M o0 w0 w1 k) (FY M o1 w0 w1 k) with hA
  set B := mkPt (FX M o0 w0 w1 (k + 1)) (FY M o1 w0 w1 (k + 1)) with hB
  set O := mkPt o0 o1 with hO
  have dAO : dist A O = Real.sqrt (w0 ^ 2 + w1 ^ 2) := dist_V_o M o0 o1 w0 w1 k
  have dBO : dist B O = Real.sqrt (w0 ^ 2 + w1 ^ 2) := dist_V_o M o0 o1 w0 w1 (k + 1)
  have dAB : dist A B ^ 2 = 2 * (w0 ^ 2 + w1 ^ 2) * (1 - Real.cos (dd M)) := dist_V_V M o0 o1 w0 w1 k
  have hsq : Real.sqrt (w0 ^ 2 + w1 ^ 2) ^ 2 = w0 ^ 2 + w1 ^ 2 := Real.sq_sqrt hw.le
  -- the angle at the centre
  have h2 : angleAt (fanTile M o0 o1 w0 w1 hM hw k) 2 = dd M := by
    unfold angleAt
    have e1 : (2 : Fin 3) + 1 = 0 := by decide
    have e2 : (2 : Fin 3) + 2 = 1 := by decide
    rw [e1, e2, hp]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    have hlaw := EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle (V := Plane) A O B
    rw [dAO, dBO] at hlaw
    have hcos : Real.cos (EuclideanGeometry.angle (V := Plane) A O B) = Real.cos (dd M) := by
      have : (w0 ^ 2 + w1 ^ 2) * Real.cos (EuclideanGeometry.angle (V := Plane) A O B) = (w0 ^ 2 + w1 ^ 2) * Real.cos (dd M) := by
        nlinarith [hlaw, hsq, dAB]
      exact mul_left_cancel₀ hw.ne' this
    exact Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
      ⟨hdpos.le, hdpi⟩ hcos
  -- the two base angles are equal
  have hbase : angleAt (fanTile M o0 o1 w0 w1 hM hw k) 0 = angleAt (fanTile M o0 o1 w0 w1 hM hw k) 1 := by
    unfold angleAt
    have e1 : (0 : Fin 3) + 1 = 1 := by decide
    have e2 : (0 : Fin 3) + 2 = 2 := by decide
    have e3 : (1 : Fin 3) + 1 = 2 := by decide
    have e4 : (1 : Fin 3) + 2 = 0 := by decide
    rw [e1, e2, e3, e4, hp]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    unfold cornerAngle
    rw [EuclideanGeometry.angle_comm B A O]
    exact EuclideanGeometry.angle_eq_angle_of_dist_eq (by rw [dist_comm, dAO, dist_comm O B, dBO])
  have hsum := Erdos634.Draft.LaczFormal.angleAt_sum (fanTile M o0 o1 w0 w1 hM hw k)
  have hs' : angleAt (fanTile M o0 o1 w0 w1 hM hw k) 0 + angleAt (fanTile M o0 o1 w0 w1 hM hw k) 1
      + angleAt (fanTile M o0 o1 w0 w1 hM hw k) 2 = Real.pi := hsum
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hM0.ne'
  have hdd : dd M = 2 * Real.pi / M := rfl
  have hab : angleAt (fanTile M o0 o1 w0 w1 hM hw k) 0 = Real.pi / 2 - Real.pi / M := by
    have : 2 * angleAt (fanTile M o0 o1 w0 w1 hM hw k) 0 = Real.pi - dd M := by linarith
    rw [hdd] at this
    have e : Real.pi / 2 - Real.pi / M = (Real.pi - 2 * Real.pi / M) / 2 := by ring
    rw [e]; linarith
  exact ⟨h2, hab, by rw [← hbase]; exact hab⟩

end Erdos634.Draft.Wk35
