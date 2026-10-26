import Mathlib
import Erdos634.Draft.LaczFormalTransport
import Erdos634.Draft.BeesonOther633I
import Erdos634.Draft.BeesonOther633G
import Erdos634.Draft.ThmDStmt2

/-!
# B633NL12: "NonSquareTiling T" (same angle multiset) versus "T itself admits a tiling" (audit gap G6)

NOTE, UNAUDITED.  Credit: Beeson, Laczkovich, Zhang (Thm 1 wording "T admits a tiling"); Laczkovich (AAA transport, `LaczTransport.transport_similar`); Beeson-Rosu, Bonfioli, Paliy, Herdt.
`nonSquareTiling_iff_admits`: `NonSquareTiling T` (a dissection of SOME triangle with the angle multiset of `T`) iff there is a dissection `D`
of `T` ITSELF (`D.target = permTri T sigma`, i.e. `T` with its vertices relabelled; same point set, `N` unchanged) with `N` not a square.
The proof redoes `transport_similar` keeping the exact vertex map (homothety, then the SSS isometry), instead of only the carrier.
-/

open Real Erdos634.Geometry Erdos634.Realizable Erdos634.DissectionMap Erdos634.LaczTransport Erdos634.SssCongruent
  EuclideanGeometry Erdos634.Draft.BeesonOther633I Erdos634.Draft.BeesonOther633G

namespace Erdos634.Draft.B633NL12

theorem transport_pts {N : ℕ} (D : CongruentDissection N) (T' : Tri)
    (h1 : ∠ (D.target.pts 0) (D.target.pts 1) (D.target.pts 2) = ∠ (T'.pts 0) (T'.pts 1) (T'.pts 2))
    (h2 : ∠ (D.target.pts 1) (D.target.pts 2) (D.target.pts 0) = ∠ (T'.pts 1) (T'.pts 2) (T'.pts 0)) :
    ∃ (σ : Equiv.Perm (Fin 3)) (D' : CongruentDissection N), D'.target = permTri T' σ := by
  obtain ⟨r, hr, hdist⟩ := sim_of_angles D.target T' 0 1 2 (by decide) (by decide) (by decide) h1 h2
  set p : Plane := D.target.pts 0 with hp
  set hom := homothetyEquiv p r hr.ne' with hhom
  have hU : (mapTri hom D.target).Congruent T' := by
    refine congruent_of_dist (fun i j => ?_)
    show dist (hom (D.target.pts i)) (hom (D.target.pts j)) = _
    rw [hhom, homothetyEquiv_dist, abs_of_pos hr, hdist]
  obtain ⟨f, σ, hf⟩ := hU
  let D₁ := scaleDissection p r hr.ne' D
  let g : Plane ≃ᵃⁱ[ℝ] Plane := f.toRealAffineIsometryEquiv
  refine ⟨σ, isoCongruentDissection g D₁, ?_⟩
  refine Tri.ext' ?_
  funext k
  rw [iso_target]
  exact hf k

theorem angles_perm_of_perm (T : Tri) (σ : Equiv.Perm (Fin 3)) :
    [T.angleAt (σ 0), T.angleAt (σ 1), T.angleAt (σ 2)].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2] := by
  have h : ∀ σ : Equiv.Perm (Fin 3), [σ 0, σ 1, σ 2].Perm [0, 1, 2] := by decide
  simpa using (h σ).map T.angleAt

theorem nonSquareTiling_iff_admits (T : Tri) :
    NonSquareTiling T ↔ ∃ (N : ℕ) (D : CongruentDissection N) (σ : Equiv.Perm (Fin 3)),
      ¬ IsSquare N ∧ D.target = permTri T σ := by
  constructor
  · rintro ⟨N, D, hN, hP⟩
    obtain ⟨σ0, hσ0⟩ := perm_equiv (a := D.target.angleAt) (b := T.angleAt) hP
    have h1 : ∠ (D.target.pts 0) (D.target.pts 1) (D.target.pts 2) =
        ∠ ((permTri T σ0).pts 0) ((permTri T σ0).pts 1) ((permTri T σ0).pts 2) := by
      have e : D.target.angleAt 1 = (permTri T σ0).angleAt 1 := by
        rw [Erdos634.Draft.ThmD.angleAt_permTri]; exact hσ0 1
      have e' : ∠ (D.target.pts 2) (D.target.pts 1) (D.target.pts 0) =
          ∠ ((permTri T σ0).pts 2) ((permTri T σ0).pts 1) ((permTri T σ0).pts 0) := e
      rw [EuclideanGeometry.angle_comm (D.target.pts 0), EuclideanGeometry.angle_comm ((permTri T σ0).pts 0)]
      exact e'
    have h2 : ∠ (D.target.pts 1) (D.target.pts 2) (D.target.pts 0) =
        ∠ ((permTri T σ0).pts 1) ((permTri T σ0).pts 2) ((permTri T σ0).pts 0) := by
      have e : D.target.angleAt 2 = (permTri T σ0).angleAt 2 := by
        rw [Erdos634.Draft.ThmD.angleAt_permTri]; exact hσ0 2
      have e' : ∠ (D.target.pts 0) (D.target.pts 2) (D.target.pts 1) =
          ∠ ((permTri T σ0).pts 0) ((permTri T σ0).pts 2) ((permTri T σ0).pts 1) := e
      rw [EuclideanGeometry.angle_comm (D.target.pts 1), EuclideanGeometry.angle_comm ((permTri T σ0).pts 1)]
      exact e'
    obtain ⟨σ, D', hD'⟩ := transport_pts D (permTri T σ0) h1 h2
    refine ⟨N, D', σ0 * σ, hN, ?_⟩
    rw [hD']
    refine Tri.ext' ?_
    rfl
  · rintro ⟨N, D, σ, hN, hD⟩
    refine ⟨N, D, hN, ?_⟩
    have h1 : ∀ k, D.target.angleAt k = T.angleAt (σ k) := fun k => by
      rw [hD]; exact Erdos634.Draft.ThmD.angleAt_permTri T σ k
    rw [h1 0, h1 1, h1 2]
    exact angles_perm_of_perm T σ

end Erdos634.Draft.B633NL12

#print axioms Erdos634.Draft.B633NL12.nonSquareTiling_iff_admits
