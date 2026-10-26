import Mathlib
import Erdos634.Draft.BRPFApex3
import Erdos634.Draft.BRPFW4L34c1

/-!
# BRPFApex4: the rotation frame at the apex and the pull-back of `ApexEnd`  (NOTE/UNAUDITED)
Credit: Michael Beeson and Rosu (Theorem 37 proof), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
`frameIso B ev`: the isometry `x |-> (inner ev (x - B), cross ev (x - B))` for a unit vector `ev`.  `apexEnd_pullback`: `ApexEnd` of the moved dissection (at the image apex, for the image direction) gives `ApexEnd` of the original.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.SideRun

namespace Erdos634.Draft.BRPFW4

variable {N : ℕ}

theorem plane_dist_sq (p q : Plane) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

/-- the rotation frame at `B` along the unit vector `ev` -/
noncomputable def frameIso (B ev : Plane) (h : ev 0 ^ 2 + ev 1 ^ 2 = 1) : Plane ≃ᵢ Plane where
  toFun x := mkPt (ev 0 * (x 0 - B 0) + ev 1 * (x 1 - B 1)) (ev 0 * (x 1 - B 1) - ev 1 * (x 0 - B 0))
  invFun y := mkPt (B 0 + ev 0 * y 0 - ev 1 * y 1) (B 1 + ev 1 * y 0 + ev 0 * y 1)
  left_inv x := by
    apply Erdos634.MarchInduction.plane_ext
    · simp only [mkPt_zero, mkPt_one]; linear_combination (x 0 - B 0) * h
    · simp only [mkPt_zero, mkPt_one]; linear_combination (x 1 - B 1) * h
  right_inv y := by
    apply Erdos634.MarchInduction.plane_ext
    · simp only [mkPt_zero, mkPt_one]; linear_combination (y 0) * h
    · simp only [mkPt_zero, mkPt_one]; linear_combination (y 1) * h
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro x y
    have h2 : dist (mkPt (ev 0 * (x 0 - B 0) + ev 1 * (x 1 - B 1)) (ev 0 * (x 1 - B 1) - ev 1 * (x 0 - B 0)))
        (mkPt (ev 0 * (y 0 - B 0) + ev 1 * (y 1 - B 1)) (ev 0 * (y 1 - B 1) - ev 1 * (y 0 - B 0))) ^ 2 = dist x y ^ 2 := by
      rw [plane_dist_sq, plane_dist_sq]
      simp only [mkPt_zero, mkPt_one]
      linear_combination ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) * h
    exact (pow_left_inj₀ dist_nonneg dist_nonneg (by norm_num)).1 h2

theorem frameIso_apply (B ev : Plane) (h : ev 0 ^ 2 + ev 1 ^ 2 = 1) (x : Plane) :
    frameIso B ev h x = mkPt (ev 0 * (x 0 - B 0) + ev 1 * (x 1 - B 1)) (ev 0 * (x 1 - B 1) - ev 1 * (x 0 - B 0)) := rfl

theorem frameIso_zero (B ev : Plane) (h : ev 0 ^ 2 + ev 1 ^ 2 = 1) : frameIso B ev h B = 0 := by
  apply Erdos634.MarchInduction.plane_ext <;> simp [frameIso_apply]

theorem frameIso_snd (B ev : Plane) (h : ev 0 ^ 2 + ev 1 ^ 2 = 1) (x : Plane) :
    (frameIso B ev h x) 1 = cross ev (x - B) := by
  simp [frameIso_apply, cross]

theorem frameIso_fst (B ev : Plane) (h : ev 0 ^ 2 + ev 1 ^ 2 = 1) (x : Plane) :
    (frameIso B ev h x) 0 = ev 0 * (x 0 - B 0) + ev 1 * (x 1 - B 1) := by
  simp [frameIso_apply]

theorem frameIso_cross (B ev : Plane) (h : ev 0 ^ 2 + ev 1 ^ 2 = 1) (x y : Plane) :
    cross (frameIso B ev h x) (frameIso B ev h y) = cross (x - B) (y - B) := by
  simp only [cross, frameIso_apply, mkPt_zero, mkPt_one, PiLp.sub_apply]
  linear_combination ((x 0 - B 0) * (y 1 - B 1) - (x 1 - B 1) * (y 0 - B 0)) * h

/-- pull-back of the printed end hypothesis along an affine isometry -/
theorem apexEnd_pullback (φ : Plane ≃ᵃⁱ[ℝ] Plane) (D : CongruentDissection N) (k m : ℕ) (B d : Plane)
    (H : ApexEnd (isoCD φ D) k m (φ B) (φ.linearIsometryEquiv d)) : ApexEnd D k m B d := by
  intro i₀ E W hV hdW hE hAng
  have hφ : ∀ (p : Plane) (t : ℝ) (v : Plane), φ (p + t • v) = φ p + t • φ.linearIsometryEquiv v := by
    intro p t v
    have := φ.map_vadd p (t • v)
    simpa [vadd_eq_add, add_comm, map_smul] using this
  obtain ⟨kv, mv, jv, hkm, hkj, hmj, hk0, hmE, hjW⟩ := hV
  have hang : ((isoCD φ D).tile i₀).localAngle (φ B) = alphaT m k := by
    have := isoCD_localAngle φ D i₀ kv
    rw [hk0] at this
    rw [this]; exact hAng
  have hV' := isoCD_hasV φ (D := D) (t := i₀) (A := B) (B := E) (C := W) ⟨kv, mv, jv, hkm, hkj, hmj, hk0, hmE, hjW⟩
  have hdW' : dist (φ W) (φ B) = (k : ℝ) ^ 2 - (m : ℝ) ^ 2 := by rw [φ.dist_map]; exact hdW
  have hE' : φ E = φ B + ((k : ℝ) ^ 2) • φ.linearIsometryEquiv d := by rw [hE]; exact hφ B _ d
  obtain ⟨T', hT', X, Y, t, ht, hVT, hX, hdist⟩ := H i₀ (φ E) (φ W) hV' hdW' hE' hang
  obtain ⟨X0, rfl⟩ := φ.surjective X
  obtain ⟨Y0, rfl⟩ := φ.surjective Y
  refine ⟨T', hT', X0, Y0, t, ht, (isoCD_hasV_iff φ).1 hVT, ?_, ?_⟩
  · apply φ.injective
    rw [hφ B t (W - B)]
    have : φ.linearIsometryEquiv (W - B) = φ W - φ B := by
      have := φ.map_vsub W B
      simpa using this
    rw [this]; exact hX
  · rw [← φ.dist_map X0 B]; exact hdist

end Erdos634.Draft.BRPFW4

#print axioms Erdos634.Draft.BRPFW4.apexEnd_pullback
#print axioms Erdos634.Draft.BRPFW4.frameIso_cross
