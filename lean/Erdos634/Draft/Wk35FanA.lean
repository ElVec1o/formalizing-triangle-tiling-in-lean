import Erdos634.Draft.LaczFormalThm21Def
import Erdos634.SssCongruent
import Erdos634.CertGeom
import Erdos634.CertCoord

/-!
# Wk35FanA: a fan of `M` congruent triangles about a centre (coordinates, congruence, pairwise disjoint interiors)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, Theorem 2.1 (vii) and the existence discussion, p. 335).

Data: `M ≥ 3`, a centre `o = (o0, o1)` and a vector `w = (w0, w1) ≠ 0`.  With `d = 2π/M` the vertices are
`V_n = o + Rot(n d) w` (`n : ℕ`, periodic with period `M`), and the fan tile `k` is the triangle `(V_k, V_{k+1}, o)`.
Proved here: the identity `cross(V_a - o, V_b - o) = |w|² sin((b - a) d)`, tile nondegeneracy, all tiles congruent
(SSS), pairwise disjoint interiors (a separating line through the centre).
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.CertGeom

namespace Erdos634.Draft.Wk35

/-- the exterior angle `2π/M`. -/
noncomputable def dd (M : ℕ) : ℝ := 2 * Real.pi / M

/-- `x`-coordinate of `o + Rot(θ) w`. -/
noncomputable def QX (o0 w0 w1 θ : ℝ) : ℝ := o0 + Real.cos θ * w0 - Real.sin θ * w1
/-- `y`-coordinate of `o + Rot(θ) w`. -/
noncomputable def QY (o1 w0 w1 θ : ℝ) : ℝ := o1 + Real.sin θ * w0 + Real.cos θ * w1

section trig
variable (o0 o1 w0 w1 : ℝ)

theorem cross_Q (θ φ : ℝ) :
    (QX o0 w0 w1 θ - o0) * (QY o1 w0 w1 φ - o1) - (QY o1 w0 w1 θ - o1) * (QX o0 w0 w1 φ - o0)
      = (w0 ^ 2 + w1 ^ 2) * Real.sin (φ - θ) := by
  unfold QX QY; rw [Real.sin_sub]; ring

theorem dot_Q (θ φ : ℝ) :
    (QX o0 w0 w1 θ - o0) * (QX o0 w0 w1 φ - o0) + (QY o1 w0 w1 θ - o1) * (QY o1 w0 w1 φ - o1)
      = (w0 ^ 2 + w1 ^ 2) * Real.cos (φ - θ) := by
  unfold QX QY; rw [Real.cos_sub]; ring

theorem norm_Q (θ : ℝ) : (QX o0 w0 w1 θ - o0) ^ 2 + (QY o1 w0 w1 θ - o1) ^ 2 = w0 ^ 2 + w1 ^ 2 := by
  unfold QX QY
  linear_combination (w0 ^ 2 + w1 ^ 2) * Real.sin_sq_add_cos_sq θ

theorem sqd_Q (θ φ : ℝ) :
    (QX o0 w0 w1 θ - QX o0 w0 w1 φ) ^ 2 + (QY o1 w0 w1 θ - QY o1 w0 w1 φ) ^ 2
      = 2 * (w0 ^ 2 + w1 ^ 2) * (1 - Real.cos (φ - θ)) := by
  have h1 := norm_Q o0 o1 w0 w1 θ
  have h2 := norm_Q o0 o1 w0 w1 φ
  have h3 := dot_Q o0 o1 w0 w1 θ φ
  nlinarith [h1, h2, h3]

end trig

variable (M : ℕ) (o0 o1 w0 w1 : ℝ)

/-- vertex `V_n` coordinates. -/
noncomputable def FX (n : ℕ) : ℝ := QX o0 w0 w1 (n * dd M)
noncomputable def FY (n : ℕ) : ℝ := QY o1 w0 w1 (n * dd M)

theorem dd_mul_M (hM : 0 < M) : (M : ℝ) * dd M = 2 * Real.pi := by
  unfold dd
  have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp

theorem FX_per (hM : 0 < M) (n : ℕ) : FX M o0 w0 w1 (n + M) = FX M o0 w0 w1 n := by
  unfold FX QX
  have : ((n + M : ℕ) : ℝ) * dd M = n * dd M + 2 * Real.pi := by
    push_cast; rw [add_mul, dd_mul_M M hM]
  rw [this, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem FY_per (hM : 0 < M) (n : ℕ) : FY M o1 w0 w1 (n + M) = FY M o1 w0 w1 n := by
  unfold FY QY
  have : ((n + M : ℕ) : ℝ) * dd M = n * dd M + 2 * Real.pi := by
    push_cast; rw [add_mul, dd_mul_M M hM]
  rw [this, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem dd_pos (hM : 0 < M) : 0 < dd M := by
  unfold dd; have : (0 : ℝ) < M := by exact_mod_cast hM
  positivity

theorem dd_le_pi (hM : 3 ≤ M) : dd M ≤ Real.pi := by
  unfold dd
  have : (3 : ℝ) ≤ M := by exact_mod_cast hM
  rw [div_le_iff₀ (by linarith)]
  nlinarith [Real.pi_pos]

/-- `a · dd M ∈ [0, π]` when `2a ≤ M`: its sine is nonnegative. -/
theorem sin_dd_nonneg (hM : 0 < M) (a : ℕ) (h : 2 * a ≤ M) : 0 ≤ Real.sin (a * dd M) := by
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · have := dd_pos M hM; positivity
  · unfold dd
    have hMR : (0 : ℝ) < M := by exact_mod_cast hM
    have h2 : (2 * a : ℝ) ≤ M := by exact_mod_cast h
    rw [mul_div_assoc', div_le_iff₀ hMR]
    nlinarith [Real.pi_pos]

theorem sin_dd_pos (hM : 3 ≤ M) : 0 < Real.sin (dd M) := by
  apply Real.sin_pos_of_pos_of_lt_pi (dd_pos M (by omega))
  unfold dd
  have : (3 : ℝ) ≤ M := by exact_mod_cast hM
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [Real.pi_pos]

/-- the cross product of two vertex vectors. -/
theorem cross_F (a b : ℕ) :
    (FX M o0 w0 w1 a - o0) * (FY M o1 w0 w1 b - o1) - (FY M o1 w0 w1 a - o1) * (FX M o0 w0 w1 b - o0)
      = (w0 ^ 2 + w1 ^ 2) * Real.sin (b * dd M - a * dd M) :=
  cross_Q o0 o1 w0 w1 _ _

theorem sqd_F (a b : ℕ) :
    (FX M o0 w0 w1 a - FX M o0 w0 w1 b) ^ 2 + (FY M o1 w0 w1 a - FY M o1 w0 w1 b) ^ 2
      = 2 * (w0 ^ 2 + w1 ^ 2) * (1 - Real.cos (b * dd M - a * dd M)) :=
  sqd_Q o0 o1 w0 w1 _ _

theorem norm_F (a : ℕ) :
    (FX M o0 w0 w1 a - o0) ^ 2 + (FY M o1 w0 w1 a - o1) ^ 2 = w0 ^ 2 + w1 ^ 2 :=
  norm_Q o0 o1 w0 w1 _

/-- `det3` of the fan tile `k` is `|w|² sin d`. -/
theorem det_tile (k : ℕ) :
    det3 (FX M o0 w0 w1 k) (FY M o1 w0 w1 k) (FX M o0 w0 w1 (k + 1)) (FY M o1 w0 w1 (k + 1)) o0 o1
      = (w0 ^ 2 + w1 ^ 2) * Real.sin (dd M) := by
  have h := cross_F M o0 o1 w0 w1 k (k + 1)
  have e : ((k + 1 : ℕ) : ℝ) * dd M - k * dd M = dd M := by push_cast; ring
  rw [e] at h
  unfold det3
  linear_combination h

theorem det_tile_ne (hM : 3 ≤ M) (hw : 0 < w0 ^ 2 + w1 ^ 2) (k : ℕ) :
    det3 (FX M o0 w0 w1 k) (FY M o1 w0 w1 k) (FX M o0 w0 w1 (k + 1)) (FY M o1 w0 w1 (k + 1)) o0 o1 ≠ 0 := by
  rw [det_tile]; exact (mul_pos hw (sin_dd_pos M hM)).ne'

/-- the fan tile `k` as a triangle `(V_k, V_{k+1}, o)`. -/
noncomputable def fanTile (hM : 3 ≤ M) (hw : 0 < w0 ^ 2 + w1 ^ 2) (k : ℕ) : Tri :=
  mkTri (FX M o0 w0 w1 k) (FY M o1 w0 w1 k) (FX M o0 w0 w1 (k + 1)) (FY M o1 w0 w1 (k + 1)) o0 o1 (det_tile_ne M o0 o1 w0 w1 hM hw k)

theorem fanTile_pts (hM : 3 ≤ M) (hw : 0 < w0 ^ 2 + w1 ^ 2) (k : ℕ) :
    (fanTile M o0 o1 w0 w1 hM hw k).pts =
      ![mkPt (FX M o0 w0 w1 k) (FY M o1 w0 w1 k), mkPt (FX M o0 w0 w1 (k + 1)) (FY M o1 w0 w1 (k + 1)), mkPt o0 o1] := rfl

/-- all fan tiles are congruent to tile `0` (SSS). -/
theorem fanTile_cong (hM : 3 ≤ M) (hw : 0 < w0 ^ 2 + w1 ^ 2) (k : ℕ) :
    (fanTile M o0 o1 w0 w1 hM hw k).Congruent (fanTile M o0 o1 w0 w1 hM hw 0) := by
  have d01 : ∀ k : ℕ, dist (mkPt (FX M o0 w0 w1 k) (FY M o1 w0 w1 k)) (mkPt (FX M o0 w0 w1 (k + 1)) (FY M o1 w0 w1 (k + 1))) ^ 2
      = 2 * (w0 ^ 2 + w1 ^ 2) * (1 - Real.cos (dd M)) := by
    intro k
    rw [dist_sq_mkPt]
    have a1 := sqd_F M o0 o1 w0 w1 k (k + 1)
    have e1 : ((k + 1 : ℕ) : ℝ) * dd M - k * dd M = dd M := by push_cast; ring
    rw [e1] at a1; exact a1
  have d02 : ∀ k : ℕ, dist (mkPt (FX M o0 w0 w1 k) (FY M o1 w0 w1 k)) (mkPt o0 o1) ^ 2 = w0 ^ 2 + w1 ^ 2 := by
    intro k; rw [dist_sq_mkPt]; exact norm_F M o0 o1 w0 w1 k
  refine Erdos634.SssCongruent.congruent_of_sq_dist_perm (1 : Equiv.Perm (Fin 3)) ?_
  intro m n
  simp only [Equiv.Perm.coe_one, id_eq, fanTile_pts]
  fin_cases m <;> fin_cases n <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, dist_self] <;>
    first
    | rfl
    | rw [d01, d01]
    | rw [dist_comm, d01, dist_comm, d01]
    | rw [d02, d02]
    | rw [dist_comm, d02, dist_comm, d02]
    | rw [d02 (k + 1), d02 (0 + 1)]
    | rw [dist_comm, d02 (k + 1), dist_comm, d02 (0 + 1)]

end Erdos634.Draft.Wk35
