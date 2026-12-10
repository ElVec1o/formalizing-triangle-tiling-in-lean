import Erdos634.Draft.Wk58I

/-!
# Wk58J: the spiral fan data and the fan union as one labelled dissection (DCG 48 (2012), Theorem 2.1 (v) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 335: "the convex polygon `V_0, ..., V_{k-1}, W, V_0` is tiled by `k` triangles of angles alpha, beta, gamma such that
the similarity ratio of any two of these triangles is rational"; "`Delta_i` is dissected into `p_i^2` congruent triangles").

`FanData k`: `E`, `q`, `d` (`k d = pi`), `z_0 = (x, y)`, a natural `n0` and naturals `nn i = q^i n0` (`i < k`).  Model `M0 = (Z_0, Z_0 + u_0, Z_0 + w_0)`, `u_0 = (Z_1 - Z_0) / n0`, `w_0 = (E - Z_0) / n0`.
`frame_u`, `frame_w`: `Z_{i+1} - Z_i = nn_i rot(i d) u_0`, `E - Z_i = nn_i rot(i d) w_0`.
`ld_fan`: `LD M0 (union_{j<m} T_j) ([Z_0] - [Z_m])` for `m <= k`;  `ld_fan_psi`: the same for the point reflection `psi p = S - p`.
-/

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.CertCoord Erdos634.Draft.Wk36

namespace Erdos634.Draft.Wk58

structure FanData (k : ℕ) where
  E : Plane
  q : ℝ
  d : ℝ
  x : ℝ
  y : ℝ
  n0 : ℕ
  hq : 0 < q
  hd0 : 0 < d
  hd1 : d < Real.pi
  hz : 0 < x ^ 2 + y ^ 2
  hkd : (k : ℝ) * d = Real.pi
  hn0 : 1 ≤ n0
  nn : ℕ → ℕ
  hnn : ∀ i < k, (nn i : ℝ) = q ^ i * n0

namespace FanData
variable {k : ℕ} (F : FanData k)

noncomputable def Z (i : ℕ) : Plane := Zp F.E F.q F.d F.x F.y i
noncomputable def u0 : Plane := (1 / (F.n0 : ℝ)) • (F.Z 1 - F.Z 0)
noncomputable def w0 : Plane := (1 / (F.n0 : ℝ)) • (F.E - F.Z 0)

theorem n0pos : (0 : ℝ) < F.n0 := by exact_mod_cast F.hn0

theorem nn_pos {i : ℕ} (hi : i < k) : 1 ≤ F.nn i := by
  have h := F.hnn i hi
  have : (0 : ℝ) < F.nn i := by rw [h]; have := F.hq; have := F.n0pos; positivity
  exact_mod_cast this

theorem K0 : 0 < cross2 F.u0 F.w0 := by
  have h := fan_pos F.E F.hq F.hd0 F.hd1 F.hz 0
  have e : cross2 F.u0 F.w0 = (1 / (F.n0 : ℝ)) ^ 2 * cross2 (Zp F.E F.q F.d F.x F.y (0 + 1) - Zp F.E F.q F.d F.x F.y 0) (F.E - Zp F.E F.q F.d F.x F.y 0) := by
    unfold u0 w0 Z cross2
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  rw [e]
  have := F.n0pos
  positivity

/-- the model tile `T_0 / n0`, vertices `(Z_0, Z_0 + u_0, Z_0 + w_0)`. -/
noncomputable def M0 : Tri := triOf (F.Z 0) (F.Z 0 + F.u0) (F.Z 0 + F.w0) (by simpa [cross2] using F.K0)

theorem zX_succ_diff (q d x y : ℝ) (i : ℕ) :
    zX q d x y (i + 1) - zX q d x y i = q ^ i * (Real.cos (i * d) * (zX q d x y 1 - zX q d x y 0) - Real.sin (i * d) * (zY q d x y 1 - zY q d x y 0)) := by
  unfold zX zY
  push_cast
  rw [add_mul, one_mul, Real.cos_add, Real.sin_add]
  simp only [pow_succ, zero_mul, Real.cos_zero, Real.sin_zero, pow_zero, one_mul, Nat.cast_one, mul_zero, Nat.cast_zero]
  ring

theorem zY_succ_diff (q d x y : ℝ) (i : ℕ) :
    zY q d x y (i + 1) - zY q d x y i = q ^ i * (Real.sin (i * d) * (zX q d x y 1 - zX q d x y 0) + Real.cos (i * d) * (zY q d x y 1 - zY q d x y 0)) := by
  unfold zX zY
  push_cast
  rw [add_mul, one_mul, Real.cos_add, Real.sin_add]
  simp only [pow_succ, zero_mul, Real.cos_zero, Real.sin_zero, pow_zero, one_mul, Nat.cast_one, mul_zero, Nat.cast_zero]
  ring

theorem frame_u {i : ℕ} (hi : i < k) :
    F.Z (i + 1) - F.Z i = (F.nn i : ℝ) • rot (Real.cos (i * F.d)) (Real.sin (i * F.d)) F.u0 := by
  have hn := F.hnn i hi
  have hn0 := F.n0pos
  ext j
  fin_cases j
  · simp only [Z, u0, Zp, rot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one, Fin.zero_eta]
    have := zX_succ_diff F.q F.d F.x F.y i
    rw [hn]
    field_simp
    first | linear_combination this | linear_combination (F.n0 : ℝ) * this
  · simp only [Z, u0, Zp, rot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one, Fin.mk_one]
    have := zY_succ_diff F.q F.d F.x F.y i
    rw [hn]
    field_simp
    first | linear_combination this | linear_combination (F.n0 : ℝ) * this

end FanData

end Erdos634.Draft.Wk58

#print axioms Erdos634.Draft.Wk58.FanData.K0
#print axioms Erdos634.Draft.Wk58.FanData.frame_u
