import Erdos634.Draft.BeesonFan7Cone

/-!
# SpokeLabels, part 3: a sector inside a cone of the same angle has the cone's rays

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

* `wd_cong`: for nonzero `p, u, v`, `wd p v = wd p u + wd u v` modulo `2 pi` (as `Real.Angle`).
* `cone_full_rays`: if `(p, q)` is a proper sector with `p, q` in the cone of `(pT, qT)` (`0 < crs pT qT`) and `wd p q = wd pT qT`, then `p` lies on
  the ray of `pT` and `q` on the ray of `qT`.  (This is the plane-geometry core of "a tile that fills the corner angle of the target has its two edges
  on the two sides".)
-/

namespace Erdos634.Draft.BeesonFan

open Erdos634.Draft.LaczFormal.Graph

theorem cz_mul' (p u v : V2) : cz p u * cz u v = (nsq u : ℂ) * cz p v := cz_mul p u v

theorem wd_cong {p u v : V2} (hp : p ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    ((wd p v : ℝ) : Real.Angle) = (wd p u : ℝ) + (wd u v : ℝ) := by
  have hprod : Complex.arg (cz p u * cz u v) = wd p v := by
    rw [cz_mul, Complex.arg_real_mul _ (nsq_pos hu)]; rfl
  have hco := Complex.arg_mul_coe_angle (cz_ne_zero hp hu) (cz_ne_zero hu hv)
  rw [hprod] at hco
  exact hco

theorem wd_self {p : V2} (hp : p ≠ 0) : wd p p = 0 := by
  have : cz p p = ((nsq p : ℝ) : ℂ) := by
    apply Complex.ext <;> simp only [cz, Complex.ofReal_re, Complex.ofReal_im] <;> simp only [dt, crs, nsq] <;> ring
  show Complex.arg (cz p p) = 0
  rw [this]; exact Complex.arg_ofReal_of_nonneg (nsq_nonneg p)

theorem wd_lt_pi_of_crs_pos {p q : V2} (h : 0 < crs p q) : wd p q < Real.pi := by
  have := Complex.arg_lt_pi_iff.mpr (Or.inr (show (cz p q).im ≠ 0 from h.ne'))
  exact this

theorem cone_full_rays {pT qT p q : V2} (hT : 0 < crs pT qT) (hs : SecOK p q)
    (hp : inCone pT qT p) (hq : inCone pT qT q) (hw : wd p q = wd pT qT) : Par p pT ∧ Par q qT := by
  have hpT : pT ≠ 0 := by
    intro h; rw [h] at hT; simp [crs] at hT
  have hqT : qT ≠ 0 := by
    intro h; rw [h] at hT; simp [crs] at hT
  have hp0 := hs.ne_p
  have hq0 := hs.ne_q
  have hsT : SecOK pT qT := Or.inl hT
  have s1 := wd_add_of_inCone hsT hp0 (Or.inr trivial) hp
  have s2 := wd_add_of_inCone hsT hq0 (Or.inr trivial) hq
  have n1 : 0 ≤ wd pT p := Complex.arg_nonneg_iff.mpr (by simpa [cz, crs] using hp.1)
  have n2 : 0 ≤ wd p qT := Complex.arg_nonneg_iff.mpr (by simpa [cz, crs] using hp.2)
  have n3 : 0 ≤ wd pT q := Complex.arg_nonneg_iff.mpr (by simpa [cz, crs] using hq.1)
  have n4 : 0 ≤ wd q qT := Complex.arg_nonneg_iff.mpr (by simpa [cz, crs] using hq.2)
  have hW := wd_lt_pi_of_crs_pos hT
  have hcong := wd_cong hpT hp0 hq0
  rw [← Real.Angle.coe_add, hw] at hcong
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hcong
  have hpi := Real.pi_pos
  have hk1 : (k : ℝ) ≤ 0 := by
    by_contra hh; push_neg at hh; nlinarith
  have hk2 : (-1 : ℝ) < k := by
    by_contra hh; push_neg at hh; nlinarith
  have hk0 : k = 0 := by
    have a : k ≤ 0 := by exact_mod_cast hk1
    have b : -1 < k := by exact_mod_cast hk2
    omega
  subst hk0
  simp at hk
  have ha : wd pT p = 0 := by linarith
  have hb : wd pT q = wd pT qT := by linarith
  refine ⟨par_of_wd_eq hpT hp0 hpT (by rw [ha, wd_self hpT]), par_of_wd_eq hpT hq0 hqT hb⟩

/-- Witness: the quarter cone `((1,0),(0,1))`; the sector `((1,0),(0,1))` itself fills it. -/
theorem cone_full_rays_witness :
    Par ((1:ℝ), (0:ℝ)) (1, 0) ∧ Par ((0:ℝ), (1:ℝ)) (0, 1) :=
  cone_full_rays (pT := (1, 0)) (qT := (0, 1)) (p := (1, 0)) (q := (0, 1)) (by simp [crs])
    (Or.inl (by simp [crs])) (by simp [inCone, crs]) (by simp [inCone, crs]) rfl

end Erdos634.Draft.BeesonFan

#print axioms Erdos634.Draft.BeesonFan.cone_full_rays
#print axioms Erdos634.Draft.BeesonFan.cone_full_rays_witness
