import Erdos634.Draft.Wk58N

/-!
# Wk58N2: Gram data of the parallelogram frame against the model, and `Z_k = Z_0 + p x_a` (DCG 48 (2012), Theorem 2.1 (v) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 335); see `Wk58N`.

`FanData.regular_dissection_fan`: the end product of the fan-only part: for a set `A` with the abstract fan/parallelogram hypotheses (`cover_A`) and naturals `p, m >= 1` with
`p q = (1 + q^k) n0`, with `S = Z_0 + Z_k + m x_c`, there is a `RegularPQ` congruent region dissection of `A` with model `M0`; every Gram hypothesis is discharged (no angle hypothesis).
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.CertCoord Erdos634.Draft.Wk36

namespace Erdos634.Draft.Wk58

namespace FanData
variable {k : ℕ} (F : FanData k)

theorem M0_pts0 : F.M0.pts 0 = F.Z 0 := by unfold M0 triOf; rfl
theorem M0_pts1 : F.M0.pts 1 = F.Z 0 + F.u0 := by unfold M0 triOf; rfl
theorem M0_pts2 : F.M0.pts 2 = F.Z 0 + F.w0 := by unfold M0 triOf; rfl

theorem gram_u (hk1 : 1 ≤ k) : ‖F.xa‖ = dist (F.M0.pts 1) (F.M0.pts 2) := by
  rw [F.M0_pts1, F.M0_pts2, dist_eq_norm, add_sub_add_left_eq_sub, F.SP]
  have hq := F.hq
  have e : F.w0 - F.q • rot (Real.cos F.d) (Real.sin F.d) F.w0 - F.w0 = -(F.q • rot (Real.cos F.d) (Real.sin F.d) F.w0) := by abel
  rw [e, norm_neg, norm_smul, norm_rot F.cs_d, Real.norm_eq_abs, abs_of_pos hq]
  unfold xa
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hq]

theorem gram_w (hk1 : 1 ≤ k) : ‖F.xc‖ = dist (F.M0.pts 1) (F.M0.pts 0) := by
  rw [F.M0_pts1, F.M0_pts0, dist_eq_norm]
  have e : F.Z 0 + F.u0 - F.Z 0 = F.u0 := by abel
  rw [e]
  unfold xc
  exact norm_rot F.cs_th _

theorem gram_uw (hk1 : 1 ≤ k) : ‖F.xa - F.xc‖ = dist (F.M0.pts 2) (F.M0.pts 0) := by
  rw [F.M0_pts2, F.M0_pts0, dist_eq_norm]
  have e : F.Z 0 + F.w0 - F.Z 0 = F.w0 := by abel
  rw [e, F.xa_sub_xc hk1, norm_neg]
  exact norm_rot F.cs_th _

theorem hP_of_arith (p : ℕ) (hpq : (p : ℝ) * F.q = (1 + F.q ^ k) * F.n0) : F.Z k = F.Z 0 + (p : ℝ) • F.xa := by
  have hn0 := F.n0pos
  ext j
  fin_cases j
  · show F.Z k 0 = F.Z 0 0 + (p : ℝ) * F.xa 0
    rw [Z_coord0, Z_coord0, zX_k, zX_zero]
    simp only [xa, w0, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, Z_coord0, zX_zero]
    field_simp
    first | linear_combination (F.x) * hpq | linear_combination (-F.x) * hpq
  · show F.Z k 1 = F.Z 0 1 + (p : ℝ) * F.xa 1
    rw [Z_coord1, Z_coord1, zY_k, zY_zero]
    simp only [xa, w0, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, Z_coord1, zY_zero]
    field_simp
    first | linear_combination (F.y) * hpq | linear_combination (-F.y) * hpq

end FanData

end Erdos634.Draft.Wk58
