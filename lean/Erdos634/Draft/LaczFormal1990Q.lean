import Mathlib
import Erdos634.Draft.LaczFormal1990N
import Erdos634.Draft.LaczFormal1990L

/-!
# Laczkovich, DCG 48 (2012), Lemma 3.9 (B4), part Q: the coordinate swap of a (congruent) region dissection

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 3.9), Beeson-Zhang.
`swapTri`, `swapR`, `swapC` (carrier = image under the coordinate swap, congruence to the same model),
`swapC_region` (`Rect W H` becomes `Rect H W`).  Used to transfer the bottom-side arguments to the left side.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection Erdos634.Laczkovich.L1990N

namespace Erdos634.Laczkovich.L1990Q

/-- the coordinate swap of the plane, a linear isometry. -/
noncomputable def sw : Plane ≃ₗᵢ[ℝ] Plane :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)

theorem sw_apply0 (z : Plane) : sw z 0 = z 1 := by
  simp [sw, LinearIsometryEquiv.piLpCongrLeft_apply]

theorem sw_apply1 (z : Plane) : sw z 1 = z 0 := by
  simp [sw, LinearIsometryEquiv.piLpCongrLeft_apply]

theorem sw_sw (z : Plane) : sw (sw z) = z := by
  ext i; fin_cases i <;> simp [sw_apply0, sw_apply1]


noncomputable def swapTri (T : Tri) : Tri where
  pts := fun k => sw (T.pts k)
  indep := by
    have := T.indep.map' (sw.toLinearEquiv.toLinearMap.toAffineMap) sw.injective
    exact this

@[simp] theorem swapTri_pts (T : Tri) (k : Fin 3) : (swapTri T).pts k = sw (T.pts k) := rfl

theorem swapTri_carrier (T : Tri) : (swapTri T).carrier = sw '' T.carrier := by
  unfold Tri.carrier
  have h := LinearMap.image_convexHull (sw.toLinearEquiv.toLinearMap) (Set.range T.pts)
  simp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv] at h
  rw [h, ← Set.range_comp]
  rfl

theorem swapTri_interior (T : Tri) : interior (swapTri T).carrier = sw '' interior T.carrier := by
  rw [swapTri_carrier]
  exact (sw.toHomeomorph.image_interior T.carrier).symm

theorem swapTri_swapTri_pts (T : Tri) (k : Fin 3) : (swapTri (swapTri T)).pts k = T.pts k := by
  simp [sw_sw]

noncomputable def swapR {N : ℕ} (R : RegionDissection N) : RegionDissection N where
  region := sw '' R.region
  tile := fun i => swapTri (R.tile i)
  covers := by
    rw [← R.covers, Set.image_iUnion]
    exact Set.iUnion_congr (fun i => swapTri_carrier _)
  interiors_disjoint := by
    intro i j hij
    simp only [swapTri_interior]
    exact Set.disjoint_image_iff sw.injective |>.mpr (R.interiors_disjoint hij)

noncomputable def swapC {N : ℕ} (C : CongruentRegionDissection N) : CongruentRegionDissection N where
  toRegionDissection := swapR C.toRegionDissection
  model := C.model
  tiles_congruent := by
    intro i
    obtain ⟨f, σ, hf⟩ := C.tiles_congruent i
    refine ⟨sw.toIsometryEquiv.symm.trans f, σ, fun k => ?_⟩
    show f (sw.toIsometryEquiv.symm (sw ((C.tile i).pts k))) = _
    have : sw.toIsometryEquiv.symm (sw ((C.tile i).pts k)) = (C.tile i).pts k := sw.toIsometryEquiv.symm_apply_apply _
    rw [this]; exact hf k


theorem swapTri_pts0 (T : Tri) (k : Fin 3) : (swapTri T).pts k 0 = T.pts k 1 := sw_apply0 _
theorem swapTri_pts1 (T : Tri) (k : Fin 3) : (swapTri T).pts k 1 = T.pts k 0 := sw_apply1 _

theorem swap_rect (W H : ℝ) : sw '' Rect W H = Rect H W := by
  ext z
  constructor
  · rintro ⟨y, ⟨h0, h1, h2, h3⟩, rfl⟩
    exact ⟨by rw [sw_apply0]; exact h2, by rw [sw_apply0]; exact h3, by rw [sw_apply1]; exact h0,
      by rw [sw_apply1]; exact h1⟩
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨sw z, ⟨?_, ?_, ?_, ?_⟩, sw_sw z⟩
    · rw [sw_apply0]; exact h2
    · rw [sw_apply0]; exact h3
    · rw [sw_apply1]; exact h0
    · rw [sw_apply1]; exact h1

theorem swapC_region {N : ℕ} (C : CongruentRegionDissection N) {W H : ℝ}
    (h : C.region = Rect W H) : (swapC C).region = Rect H W := by
  show sw '' C.region = _
  rw [h, swap_rect]

end Erdos634.Laczkovich.L1990Q
