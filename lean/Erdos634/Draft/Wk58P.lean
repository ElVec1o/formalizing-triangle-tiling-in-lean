import Erdos634.Draft.Wk58N3

/-!
# Wk58P: the angles of the model tile `M0 = T_0 / n0` are `(alpha, beta, gamma)` (DCG 48 (2012), Theorem 2.1 (v) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 335: "`E V_1 / E V_0 = sin alpha / sin beta`", the triangle `E V_0 V_1` has the angles `alpha, beta, gamma`).

For `F : FanData k` with `F.d = gamma`, `alpha + beta + gamma = pi`, `alpha, beta > 0`, `F.q = sin alpha / sin beta`:
* `w0_eq`: `w_0 = (sin beta / sin gamma) rot(alpha) u_0` (from `SP`, `u_0 = w_0 - q rot(d) w_0`, by `q sin beta = sin alpha`, `sin(alpha + beta) = sin gamma`);
* `angles_M0`: `angleAt M0 0 = alpha`, `angleAt M0 1 = beta`, `angleAt M0 2 = gamma` (slot 2 from the rotation by `d`, slot 0 from `w0_eq`, slot 1 from the angle sum).
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.CertCoord Erdos634.Draft.Wk36 Erdos634.TilePlacement

namespace Erdos634.Draft.Wk58

theorem angle_rot {u : Plane} (hu : u ≠ 0) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) :
    InnerProductGeometry.angle u (rot (Real.cos θ) (Real.sin θ) u) = θ := by
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by rw [add_comm]; exact Real.sin_sq_add_cos_sq _
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hcosang : Real.cos (InnerProductGeometry.angle u (rot (Real.cos θ) (Real.sin θ) u)) = Real.cos θ := by
    rw [InnerProductGeometry.cos_angle, norm_rot hcs, inner_plane]
    unfold rot
    simp only [mkPt_zero, mkPt_one]
    have e : u 0 * (Real.cos θ * u 0 - Real.sin θ * u 1) + u 1 * (Real.sin θ * u 0 + Real.cos θ * u 1) = Real.cos θ * ‖u‖ ^ 2 := by
      rw [norm_sq_plane]; ring
    rw [e]
    field_simp
  apply Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ ⟨h0.le, h1.le⟩
  exact hcosang

namespace FanData
variable {k : ℕ} (F : FanData k)

theorem w0_ne : F.w0 ≠ 0 := by
  intro h
  have := F.K0
  rw [h] at this
  simp [cross2] at this

theorem u0_ne : F.u0 ≠ 0 := by
  intro h
  have := F.K0
  rw [h] at this
  simp [cross2] at this

theorem w0_eq {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : F.d = γ) (hsum : α + β + γ = Real.pi)
    (hq : F.q = Real.sin α / Real.sin β) :
    F.w0 = (Real.sin β / Real.sin γ) • rot (Real.cos α) (Real.sin α) F.u0 := by
  subst hγ
  have hsb : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith [F.hd0])
  have hsg : 0 < Real.sin F.d := Real.sin_pos_of_pos_of_lt_pi F.hd0 F.hd1
  have hqs : F.q * Real.sin β = Real.sin α := by rw [hq]; field_simp
  have hβe : β = Real.pi - α - F.d := by linarith
  have hsin_ad : Real.sin (α + F.d) = Real.sin β := by
    rw [hβe]; rw [show Real.pi - α - F.d = Real.pi - (α + F.d) by ring, Real.sin_pi_sub]
  have hcos_ad : Real.cos (α + F.d) = -Real.cos β := by
    rw [hβe]; rw [show Real.pi - α - F.d = Real.pi - (α + F.d) by ring, Real.cos_pi_sub]; ring
  have hsab : Real.sin (α + β) = Real.sin F.d := by
    rw [show α + β = Real.pi - F.d by linarith, Real.sin_pi_sub]
  rw [Real.sin_add] at hsin_ad hsab
  rw [Real.cos_add] at hcos_ad
  have hSP := F.SP
  have e1 : (Real.sin β / Real.sin F.d) * (Real.cos α - F.q * (Real.cos α * Real.cos F.d - Real.sin α * Real.sin F.d)) = 1 := by
    have : Real.cos α * Real.cos F.d - Real.sin α * Real.sin F.d = -Real.cos β := hcos_ad
    rw [this]
    field_simp
    rw [hq]
    field_simp
    linarith [hsab]
  have e2 : (Real.sin β / Real.sin F.d) * (Real.sin α - F.q * (Real.sin α * Real.cos F.d + Real.cos α * Real.sin F.d)) = 0 := by
    have : Real.sin α * Real.cos F.d + Real.cos α * Real.sin F.d = Real.sin β := by
      have := hsin_ad
      linarith
    rw [this, hqs]; ring
  rw [hSP]
  ext j
  fin_cases j
  · simp only [rot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one, Fin.zero_eta]
    linear_combination (-(F.w0 0)) * e1 + (F.w0 1) * e2
  · simp only [rot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one, Fin.mk_one]
    linear_combination (-(F.w0 1)) * e1 - (F.w0 0) * e2

end FanData

end Erdos634.Draft.Wk58

#print axioms Erdos634.Draft.Wk58.angle_rot
#print axioms Erdos634.Draft.Wk58.FanData.w0_eq
