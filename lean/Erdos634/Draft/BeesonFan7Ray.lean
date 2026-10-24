import Erdos634.Draft.LaczFormalGraphFan

/-!
# SpokeLabels, part 1: uniqueness of a ray at a given angle inside a cone; the angle splits at an inner ray

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, the vertex-fan arguments), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Plane-geometry tool in the corpus's own conventions (`V2`, `crs`, `dt`, `inCone`, `wd p q = Complex.arg ⟨dt p q, crs p q⟩`):

* `par_of_wd_eq`: two nonzero vectors making the same oriented angle `wd p ·` with a nonzero reference `p` are parallel (same ray).
* `wd_add_of_inCone`: for a sector `SecOK p q` and a nonzero `z` in `inCone p q`, `wd p z + wd z q = wd p q`.
* `ray_unique_in_cone`: two nonzero vectors of `inCone p q` with the same angle from `p` lie on one ray.
* `ray_full_angle`: a nonzero vector `z` in `inCone p q` with `wd p z = wd p q` lies on the ray of `q`.
-/

namespace Erdos634.Draft.BeesonFan

open Erdos634.Draft.LaczFormal.Graph

/-- The complex number whose argument is `wd p q`. -/
def cz (p q : V2) : ℂ := ⟨dt p q, crs p q⟩

theorem wd_eq_arg_cz (p q : V2) : wd p q = Complex.arg (cz p q) := rfl

theorem cz_ne_zero {p q : V2} (hp : p ≠ 0) (hq : q ≠ 0) : cz p q ≠ 0 := by
  intro h
  have h1 : dt p q = 0 := congrArg Complex.re h
  have h2 : crs p q = 0 := congrArg Complex.im h
  apply hq
  refine eq_zero_of_crs_dt hp ?_ ?_
  · unfold crs at *; linarith
  · unfold dt at *; linarith

theorem par_of_wd_eq {p u v : V2} (hp : p ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (h : wd p u = wd p v) : Par u v := by
  have hzu := cz_ne_zero hp hu
  have hzv := cz_ne_zero hp hv
  have h' : Complex.arg (cz p u) = Complex.arg (cz p v) := h
  rw [Complex.arg_eq_arg_iff hzu hzv] at h'
  set k : ℝ := ‖cz p v‖ / ‖cz p u‖ with hk
  have hkpos : 0 < k := div_pos (norm_pos_iff.mpr hzv) (norm_pos_iff.mpr hzu)
  have hre := congrArg Complex.re h'
  have him := congrArg Complex.im h'
  have e1 : k * dt p u = dt p v := by
    simpa [cz, ← Complex.ofReal_div] using hre
  have e2 : k * crs p u = crs p v := by
    simpa [cz, ← Complex.ofReal_div] using him
  have hn : 0 < nsq p := nsq_pos hp
  have f1 : nsq p * v.1 = nsq p * (k * u.1) := by
    have a : nsq p * v.1 = p.1 * dt p v - p.2 * crs p v := by unfold nsq dt crs; ring
    have b : nsq p * u.1 = p.1 * dt p u - p.2 * crs p u := by unfold nsq dt crs; ring
    rw [a, ← e1, ← e2]; nlinarith [b]
  have f2 : nsq p * v.2 = nsq p * (k * u.2) := by
    have a : nsq p * v.2 = p.2 * dt p v + p.1 * crs p v := by unfold nsq dt crs; ring
    have b : nsq p * u.2 = p.2 * dt p u + p.1 * crs p u := by unfold nsq dt crs; ring
    rw [a, ← e1, ← e2]; nlinarith [b]
  have g1 : v.1 = k * u.1 := mul_left_cancel₀ hn.ne' f1
  have g2 : v.2 = k * u.2 := mul_left_cancel₀ hn.ne' f2
  exact (smul_par hkpos hu (Prod.ext g1 g2)).symm

theorem cz_mul (p z q : V2) : cz p z * cz z q = (nsq z : ℂ) * cz p q := by
  apply Complex.ext <;> simp only [cz, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;> unfold dt crs nsq <;> ring

/-- The angle of a sector splits at an inner ray. -/
theorem wd_add_of_inCone {p q z : V2} (hs : SecOK p q) (hz : z ≠ 0) (hc : inCone p z z ∨ True)
    (hin : inCone p q z) : wd p z + wd z q = wd p q := by
  have hp := hs.ne_p
  have hq := hs.ne_q
  have h1 : 0 ≤ wd p z := Complex.arg_nonneg_iff.mpr (by simpa [cz, crs] using hin.1)
  have h2 : 0 ≤ wd z q := Complex.arg_nonneg_iff.mpr (by simpa [cz, crs] using hin.2)
  have h3 := wd_le_pi p z
  have h4 := wd_le_pi z q
  have h5 := wd_pos hs
  have h6 := wd_le_pi p q
  have hprod : Complex.arg (cz p z * cz z q) = wd p q := by
    rw [cz_mul, Complex.arg_real_mul _ (nsq_pos hz)]; rfl
  have hco := Complex.arg_mul_coe_angle (cz_ne_zero hp hz) (cz_ne_zero hz hq)
  rw [hprod] at hco
  have hco' : ((wd p z + wd z q : ℝ) : Real.Angle) = (wd p q : Real.Angle) := by
    rw [Real.Angle.coe_add]; exact hco.symm
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hco'
  have hpi := Real.pi_pos
  have hk1 : (k : ℝ) < 1 := by
    by_contra hh; push_neg at hh; nlinarith
  have hk2 : (-1 : ℝ) < k := by
    by_contra hh; push_neg at hh; nlinarith
  have hk0 : k = 0 := by
    have a : k < 1 := by exact_mod_cast hk1
    have b : -1 < k := by exact_mod_cast hk2
    omega
  subst hk0
  simp at hk; linarith

theorem ray_unique_in_cone {p q u v : V2} (hs : SecOK p q) (hu : u ≠ 0) (hv : v ≠ 0)
    (_ : inCone p q u) (_ : inCone p q v) (h : wd p u = wd p v) : Par u v :=
  par_of_wd_eq hs.ne_p hu hv h

/-- A nonzero vector of the cone making the full cone angle with `p` lies on the ray of `q`. -/
theorem ray_full_angle {p q z : V2} (hs : SecOK p q) (hz : z ≠ 0) (hin : inCone p q z)
    (h : wd p z = wd p q) : Par z q :=
  par_of_wd_eq hs.ne_p hz hs.ne_q h

/-- Angle-additivity form: if `z` is in the cone and `wd p z = wd p q` then the angle between `z` and `q` is `0`. -/
theorem wd_zero_of_full {p q z : V2} (hs : SecOK p q) (hz : z ≠ 0) (hin : inCone p q z)
    (h : wd p z = wd p q) : wd z q = 0 := by
  have := wd_add_of_inCone hs hz (Or.inr trivial) hin
  linarith

/-- Witness: the square corner `(1,0),(0,1)`: the diagonal ray `(1,1)` is in the cone and at angle `pi/4`, and the ray of `(2,2)` is
the same ray; the vector `(1,2)` is a different ray. -/
theorem witness_cone : SecOK (1, 0) (0, 1) ∧ inCone (1, 0) (0, 1) (1, 1) ∧ inCone (1, 0) (0, 1) (2, 2) ∧
    wd (1, 0) (1, 1) = wd (1, 0) (2, 2) ∧ Par (1, 1) (2, 2) ∧ wd (1, 0) (1, 1) + wd (1, 1) (0, 1) = wd (1, 0) (0, 1) := by
  have hs : SecOK ((1:ℝ), (0:ℝ)) (0, 1) := Or.inl (by simp [crs])
  have hi : inCone ((1:ℝ), (0:ℝ)) (0, 1) (1, 1) := by simp [inCone, crs]
  refine ⟨hs, hi, by simp [inCone, crs], ?_, ?_, wd_add_of_inCone hs (by simp) (Or.inr trivial) hi⟩
  · have : cz (1, 0) (2, 2) = 2 * cz (1, 0) (1, 1) := by apply Complex.ext <;> simp [cz, dt, crs]
    unfold wd; show Complex.arg (cz _ _) = Complex.arg (cz _ _)
    rw [this]; exact (Complex.arg_real_mul _ (by norm_num : (0:ℝ) < 2)).symm.trans (by simp)
  · exact par_of_wd_eq (p := (1, 0)) (by simp) (by simp) (by simp) (by
      have : cz (1, 0) (2, 2) = 2 * cz (1, 0) (1, 1) := by apply Complex.ext <;> simp [cz, dt, crs]
      show Complex.arg (cz _ _) = Complex.arg (cz _ _)
      rw [this]; exact (Complex.arg_real_mul _ (by norm_num : (0:ℝ) < 2)).symm.trans (by simp))

end Erdos634.Draft.BeesonFan

#print axioms Erdos634.Draft.BeesonFan.par_of_wd_eq
#print axioms Erdos634.Draft.BeesonFan.wd_add_of_inCone
#print axioms Erdos634.Draft.BeesonFan.ray_full_angle
#print axioms Erdos634.Draft.BeesonFan.witness_cone
