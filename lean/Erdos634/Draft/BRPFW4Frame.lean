import Mathlib
import Erdos634.Draft.SideRunGCornerMain
import Erdos634.RouteOneVertexKill

/-!
Credit: Michael Beeson and Rosu (the standing frame of Section 11: a side `S` of `T` on a line), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4, blocker 2 (M3): the normal frame of ANY side of ANY target triangle  (NOTE/UNAUDITED)
`frame_any`: for a congruent dissection `D₀` whose model has sides `ef, f²-e², f²` and ANY ordering `τ` of the target vertices, an isometry `g` and `L, ax, ay` with `g(τ 0) = (0,0)`, `g(τ 1) = (L,0)` and a `SetupG`
(target = `Tg L ax ay`).  It is the part of `SideRunGA.setup_of_corners` that does not use the corner hypotheses.
-/

open scoped Classical

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.SideRun Erdos634.Draft.SideRunG Erdos634.Draft.SideRunGA Erdos634.BaseBetaTargetCoord
  Erdos634.Draft.FDBBaseBetaE1 Erdos634.MarchInduction

variable {N : ℕ}

theorem frame_any (e f : ℕ) (he : 1 ≤ e) (hef : e < f) (hco : Nat.Coprime e f)
    (D₀ : CongruentDissection N)
    (hMod : HasSides D₀.model ((e : ℝ) * f) ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) ((f : ℝ) ^ 2))
    (τ : Equiv.Perm (Fin 3)) :
    ∃ (D : CongruentDissection N) (g : Plane ≃ᵢ Plane) (L ax ay : ℝ),
      0 < L ∧ dist (D₀.target.pts (τ 0)) (D₀.target.pts (τ 1)) = L ∧
      (∀ i m, (D.tile i).pts m = g ((D₀.tile i).pts m)) ∧
      g (D₀.target.pts (τ 0)) = mkPt 0 0 ∧ g (D₀.target.pts (τ 1)) = mkPt L 0 ∧
      SetupG D e f (modelAlpha (e : ℝ) (f : ℝ)) (modelBeta (e : ℝ) (f : ℝ))
          (2 * modelAlpha (e : ℝ) (f : ℝ) + modelBeta (e : ℝ) (f : ℝ)) L ax ay ∧
      (∀ k, g (D₀.target.pts k) = D.target.pts (τ.symm k)) := by
  have hT := D₀.target.indep.injective
  have h01 : D₀.target.pts (τ 0) ≠ D₀.target.pts (τ 1) :=
    fun h => absurd (τ.injective (hT h)) (by decide)
  have h02 : D₀.target.pts (τ 0) ≠ D₀.target.pts (τ 2) :=
    fun h => absurd (τ.injective (hT h)) (by decide)
  have h12 : D₀.target.pts (τ 1) ≠ D₀.target.pts (τ 2) :=
    fun h => absurd (τ.injective (hT h)) (by decide)
  obtain ⟨L, hLdef⟩ : ∃ L, L = dist (D₀.target.pts (τ 0)) (D₀.target.pts (τ 1)) := ⟨_, rfl⟩
  obtain ⟨d1, hd1def⟩ : ∃ d1, d1 = dist (D₀.target.pts (τ 2)) (D₀.target.pts (τ 0)) := ⟨_, rfl⟩
  obtain ⟨d2, hd2def⟩ : ∃ d2, d2 = dist (D₀.target.pts (τ 2)) (D₀.target.pts (τ 1)) := ⟨_, rfl⟩
  have hL : 0 < L := by rw [hLdef]; exact dist_pos.mpr h01
  have hd1 : 0 < d1 := by rw [hd1def]; exact dist_pos.mpr h02.symm
  have hd2 : 0 < d2 := by rw [hd2def]; exact dist_pos.mpr h12.symm
  obtain ⟨θ, hθdef⟩ : ∃ θ, θ = cornerAngle (D₀.target.pts (τ 2)) (D₀.target.pts (τ 0))
    (D₀.target.pts (τ 1)) := ⟨_, rfl⟩
  have hcomm : cornerAngle (D₀.target.pts (τ 2)) (D₀.target.pts (τ 0)) (D₀.target.pts (τ 1)) =
      cornerAngle (D₀.target.pts (τ 1)) (D₀.target.pts (τ 0)) (D₀.target.pts (τ 2)) := by
    unfold cornerAngle; exact EuclideanGeometry.angle_comm _ _ _
  have hθ0 : 0 < θ := by
    have h := Erdos634.MarchFlank.cornerAngle_pos (D₀.target.relabel τ) 0
    simp only [Tri.relabel_pts] at h
    rw [hθdef, hcomm]; exact h
  have hθπ : θ < Real.pi := by
    have h := Erdos634.RouteOneVertexKill.cornerAngle_lt_pi (D₀.target.relabel τ) 0
    simp only [Tri.relabel_pts] at h
    rw [hθdef, hcomm]; exact h
  have e_rp : dist (D₀.target.pts (τ 2)) (D₀.target.pts (τ 0)) = d1 := hd1def.symm
  have e_rq : dist (D₀.target.pts (τ 2)) (D₀.target.pts (τ 1)) = d2 := hd2def.symm
  have e_pq : dist (D₀.target.pts (τ 0)) (D₀.target.pts (τ 1)) = L := hLdef.symm
  have e_qp : dist (D₀.target.pts (τ 1)) (D₀.target.pts (τ 0)) = L := by rw [dist_comm]; exact e_pq
  have lawA : d2 ^ 2 = d1 ^ 2 + L ^ 2 - 2 * d1 * L * Real.cos θ := by
    have h := EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
      (D₀.target.pts (τ 2)) (D₀.target.pts (τ 0)) (D₀.target.pts (τ 1))
    rw [e_rq, e_rp, e_qp] at h
    have hc : Real.cos (EuclideanGeometry.angle (D₀.target.pts (τ 2)) (D₀.target.pts (τ 0))
        (D₀.target.pts (τ 1))) = Real.cos θ := by rw [hθdef]; rfl
    rw [hc] at h
    linear_combination h
  obtain ⟨hay, hdQ, hdA⟩ := apex_dists hd1 hd2.le hθ0 hθπ lawA
  have hay' := hay
  have h12 : dist ((Tg L (d1 * Real.cos θ) (d1 * Real.sin θ) hL hay).pts 1) ((Tg L (d1 * Real.cos θ) (d1 * Real.sin θ) hL hay).pts 2)
      = dist (mkPt L 0) (mkPt (d1 * Real.cos θ) (d1 * Real.sin θ)) := rfl
  have h20 : dist ((Tg L (d1 * Real.cos θ) (d1 * Real.sin θ) hL hay).pts 2) ((Tg L (d1 * Real.cos θ) (d1 * Real.sin θ) hL hay).pts 0)
      = dist (mkPt (d1 * Real.cos θ) (d1 * Real.sin θ)) (mkPt 0 0) := rfl
  have h01 : dist ((Tg L (d1 * Real.cos θ) (d1 * Real.sin θ) hL hay).pts 0) ((Tg L (d1 * Real.cos θ) (d1 * Real.sin θ) hL hay).pts 1) = L := by
    show dist (mkPt 0 0) (mkPt L 0) = L
    have := dist_mkPt_base 0 L hL.le
    rwa [zero_add] at this
  have c1 : dist (D₀.target.pts (τ 1)) (D₀.target.pts (τ 2)) = dist (mkPt L 0) (mkPt (d1 * Real.cos θ) (d1 * Real.sin θ)) := by
    rw [hdQ, dist_comm, ← hd2def]
  have c2 : dist (D₀.target.pts (τ 2)) (D₀.target.pts (τ 0)) = dist (mkPt (d1 * Real.cos θ) (d1 * Real.sin θ)) (mkPt 0 0) := by
    rw [hdA, ← hd1def]
  obtain ⟨g, hg0⟩ := exists_iso_of_dist3 (T := D₀.target.relabel τ) (U := Tg L (d1 * Real.cos θ) (d1 * Real.sin θ) hL hay)
    (by rw [Tri.relabel_pts, Tri.relabel_pts]; exact hLdef.symm.trans h01.symm)
    (by rw [Tri.relabel_pts, Tri.relabel_pts]; exact c1.trans h12.symm)
    (by rw [Tri.relabel_pts, Tri.relabel_pts]; exact c2.trans h20.symm)
  have hg : ∀ k, g (D₀.target.pts k) = (Tg L (d1 * Real.cos θ) (d1 * Real.sin θ) hL hay).pts (τ.symm k) := by
    intro k
    have := hg0 (τ.symm k)
    rwa [Tri.relabel_pts, Equiv.apply_symm_apply] at this
  obtain ⟨σm, m0, m1, m2⟩ := sideOpp_relabel_of_hasSides hMod
  have hmod : D₀.model.Congruent (D₀.model.relabel σm) := Tri.congruent_relabel D₀.model σm
  have hMD := modelDataG_of_sides (Erdos634.E1NormalForm.normalFormC D₀ g τ.symm hmod) he hef m0 m1 m2
  exact ⟨Erdos634.E1NormalForm.normalFormC D₀ g τ.symm hmod, g, L, d1 * Real.cos θ, d1 * Real.sin θ, hL, hLdef.symm,
    fun _ _ => rfl, hg0 0, hg0 1,
    ⟨he, hef, hco, hMD, angleData_model e f he hef, hL, hay,
      fun _ _ => Erdos634.E1NormalForm.normalFormC_target D₀ hg hmod⟩,
    fun k => by rw [hg k, Erdos634.E1NormalForm.normalFormC_target D₀ hg hmod]⟩

end Erdos634.Draft.BRPFW4
