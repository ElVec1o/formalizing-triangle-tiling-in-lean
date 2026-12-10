import Erdos634.Draft.Wk58M

/-!
# Wk58N: the parallelogram frame from the fan alone: `x_a = q w_0`, `x_c = rot((k-1) d) u_0` (DCG 48 (2012), Theorem 2.1 (v) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 335: "the angles of the parallelogram `W' V_0 W V_k` are `alpha + gamma` and `beta`. Since `W V_k` is a rational
multiple of `V_0 V_1` and `V_0 W` is a rational multiple of `E V_0`, ... by (i) the parallelogram can be tiled"); the Gram data below are the content of that sentence.

The point: no angle `alpha, beta` is needed.  From `z_1 = q rot(d) z_0` alone (`SP`: `u_0 = w_0 - q rot(d) w_0`) and `k d = pi` one gets `rot((k-1) d) u_0 = rot((k-1) d) w_0 + q w_0`, hence
`x_a - x_c = -rot((k-1) d) w_0`, so all three Gram equalities hold by rotation invariance of the norm, and `cross2 x_a x_c = q sin d |w_0|^2 > 0`.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.CertCoord Erdos634.Draft.Wk36

namespace Erdos634.Draft.Wk58

theorem rot_comp (c s c' s' : ℝ) (v : Plane) : rot c s (rot c' s' v) = rot (c * c' - s * s') (s * c' + c * s') v := by
  ext j; fin_cases j <;> simp [rot, mkPt_zero, mkPt_one] <;> ring

theorem rot_one_zero (v : Plane) : rot 1 0 v = v := by
  ext j; fin_cases j <;> simp [rot, mkPt_zero, mkPt_one]

theorem rot_smul (c s a : ℝ) (v : Plane) : rot c s (a • v) = a • rot c s v := by
  ext j; fin_cases j <;> simp [rot, mkPt_zero, mkPt_one] <;> ring

theorem rot_sub' (c s : ℝ) (v v' : Plane) : rot c s (v - v') = rot c s v - rot c s v' := (rot_sub c s v v').symm

theorem cross2_smul_left' (a : ℝ) (u w : Plane) : cross2 (a • u) w = a * cross2 u w := by
  unfold cross2; simp only [PiLp.smul_apply, smul_eq_mul]; ring

namespace FanData
variable {k : ℕ} (F : FanData k)

/-- the spiral relation in the scaled frame: `u_0 = w_0 - q rot(d) w_0`. -/
theorem SP : F.u0 = F.w0 - F.q • rot (Real.cos F.d) (Real.sin F.d) F.w0 := by
  have hn0 := F.n0pos
  ext j
  fin_cases j
  · simp only [Z, u0, w0, Zp, rot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one, Fin.zero_eta, zX, zY]
    simp
    field_simp
    ring
  · simp only [Z, u0, w0, Zp, rot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one, Fin.mk_one, zX, zY]
    simp
    field_simp
    ring

/-- the parallelogram frame. -/
noncomputable def xa : Plane := F.q • F.w0
noncomputable def xc : Plane := rot (Real.cos (((k - 1 : ℕ) : ℝ) * F.d)) (Real.sin (((k - 1 : ℕ) : ℝ) * F.d)) F.u0

theorem cs_th : Real.cos (((k - 1 : ℕ) : ℝ) * F.d) ^ 2 + Real.sin (((k - 1 : ℕ) : ℝ) * F.d) ^ 2 = 1 := by
  rw [add_comm]; exact Real.sin_sq_add_cos_sq _

theorem cs_d : Real.cos F.d ^ 2 + Real.sin F.d ^ 2 = 1 := by
  rw [add_comm]; exact Real.sin_sq_add_cos_sq _

theorem th_add_d (hk1 : 1 ≤ k) : ((k - 1 : ℕ) : ℝ) * F.d + F.d = Real.pi := by
  have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; simp
  rw [this]; linarith [F.hkd]

theorem xa_sub_xc (hk1 : 1 ≤ k) :
    F.xa - F.xc = -rot (Real.cos (((k - 1 : ℕ) : ℝ) * F.d)) (Real.sin (((k - 1 : ℕ) : ℝ) * F.d)) F.w0 := by
  unfold xa xc
  rw [F.SP, rot_sub' _ _ F.w0, rot_smul, rot_comp]
  have hc : Real.cos (((k - 1 : ℕ) : ℝ) * F.d) * Real.cos F.d - Real.sin (((k - 1 : ℕ) : ℝ) * F.d) * Real.sin F.d = -1 := by
    rw [← Real.cos_add, F.th_add_d hk1, Real.cos_pi]
  have hs : Real.sin (((k - 1 : ℕ) : ℝ) * F.d) * Real.cos F.d + Real.cos (((k - 1 : ℕ) : ℝ) * F.d) * Real.sin F.d = 0 := by
    rw [← Real.sin_add, F.th_add_d hk1, Real.sin_pi]
  rw [hc, hs]
  have hneg : rot (-1) 0 F.w0 = -F.w0 := by ext j; fin_cases j <;> simp [rot, mkPt_zero, mkPt_one]
  rw [hneg]
  module

theorem cross_xa_xc (hk1 : 1 ≤ k) : 0 < cross2 F.xa F.xc := by
  have h1 : F.xc = F.xa + rot (Real.cos (((k - 1 : ℕ) : ℝ) * F.d)) (Real.sin (((k - 1 : ℕ) : ℝ) * F.d)) F.w0 := by
    have := F.xa_sub_xc hk1
    have h2 : F.xa - F.xc = -(rot (Real.cos (((k - 1 : ℕ) : ℝ) * F.d)) (Real.sin (((k - 1 : ℕ) : ℝ) * F.d)) F.w0) := this
    have h3 : F.xc = F.xa + rot (Real.cos (((k - 1 : ℕ) : ℝ) * F.d)) (Real.sin (((k - 1 : ℕ) : ℝ) * F.d)) F.w0 := by
      rw [← sub_eq_zero] at h2 ⊢
      rw [← neg_eq_zero, ← h2]; abel
    exact h3
  rw [h1]
  unfold xa
  set θ := ((k - 1 : ℕ) : ℝ) * F.d with hθ
  have e : cross2 (F.q • F.w0) (F.q • F.w0 + rot (Real.cos θ) (Real.sin θ) F.w0) = F.q * cross2 F.w0 (rot (Real.cos θ) (Real.sin θ) F.w0) := by
    unfold cross2 rot
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, mkPt_zero, mkPt_one]
    ring
  rw [e]
  have e2 : cross2 F.w0 (rot (Real.cos θ) (Real.sin θ) F.w0) = Real.sin θ * (F.w0 0 ^ 2 + F.w0 1 ^ 2) := by
    unfold cross2 rot
    simp only [mkPt_zero, mkPt_one]
    ring
  rw [e2]
  have hsin : Real.sin θ = Real.sin F.d := by
    have : θ = Real.pi - F.d := by rw [hθ]; linarith [F.th_add_d hk1]
    rw [this, Real.sin_pi_sub]
  rw [hsin]
  have hs : 0 < Real.sin F.d := Real.sin_pos_of_pos_of_lt_pi F.hd0 F.hd1
  have hw : 0 < F.w0 0 ^ 2 + F.w0 1 ^ 2 := by
    have hK := F.K0
    by_contra hcon
    push Not at hcon
    have h0 : F.w0 0 = 0 := by nlinarith [sq_nonneg (F.w0 0), sq_nonneg (F.w0 1)]
    have h1 : F.w0 1 = 0 := by nlinarith [sq_nonneg (F.w0 0), sq_nonneg (F.w0 1)]
    unfold cross2 at hK
    rw [h0, h1] at hK
    simp at hK
  have := F.hq
  positivity

end FanData

end Erdos634.Draft.Wk58

#print axioms Erdos634.Draft.Wk58.FanData.SP
#print axioms Erdos634.Draft.Wk58.FanData.xa_sub_xc
#print axioms Erdos634.Draft.Wk58.FanData.cross_xa_xc
