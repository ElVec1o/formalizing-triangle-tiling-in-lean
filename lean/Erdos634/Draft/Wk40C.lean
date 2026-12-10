import Mathlib
import Erdos634.Draft.Wk40B
import Erdos634.Draft.LaczFormalTransport
import Erdos634.Draft.BeesonCor5
import Erdos634.Draft.LaczFormalBZ5
import Erdos634.Draft.LaczFormal9z4
import Erdos634.Draft.LaczFormalL35Print

/-!
# Wk40C: transport machinery for (iv): a regular triangle `P` as a `Tri`, explicit similarity transport of a congruent dissection, angle bookkeeping

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Math. 140 (1995), Theorem 3.1; Discrete Comput. Geom. 48 (2012), Theorem 2.1 (iv)); `transport_explicit` is `LaczTransport.transport_similar`
(this project) with its construction exposed (the vertex map `phi`), which is what a regularity count needs.

* `poly3_tri`: an equilateral `P : ConvPoly 3` is the triangle `T'` (same carrier, same vertices, all angles `pi/3`).
* `angle_perm_of_congruent`: congruent triangles have the same angles up to a vertex permutation.
* `transport_explicit`: `transport_similar` with `(D'.tile i).pts k = phi ((D.tile i).pts k)`.
* `cntR_map`: corner counts are equivariant under a bijection of the plane.
* `localAngle_equi`: an equilateral triangle has local angle in `Q pi` at every point.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.TilePlacement Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal.RG
  Erdos634.Draft.LaczFormal.Graph Erdos634.Realizable Erdos634.DissectionMap Erdos634.LaczL35 EuclideanGeometry

namespace Erdos634.Draft.Wk40

theorem poly3_tri (P : ConvPoly 3) (hside : ∀ i, P.side i = P.side 0) :
    ∃ T' : Tri, T'.carrier = P.carrier ∧ (∀ k, T'.angleAt k = Real.pi / 3) ∧ (∀ k, T'.pts k = P.v k) := by
  have h : 0 < cross2 (P.v 1 - P.v 0) (P.v 2 - P.v 0) := by
    have := P.left 0 2 (by decide) (by decide)
    simpa using this
  set Q := convPoly3 (P.v 0) (P.v 1) (P.v 2) h with hQ
  have hQv : Q.v = P.v := by
    funext i; fin_cases i <;> rfl
  have hQs : ∀ i, Q.side i = Q.side 0 := by
    intro i
    have e : ∀ j, Q.side j = P.side j := by
      intro j; unfold ConvPoly.side; rw [hQv]
    rw [e, e]; exact hside i
  refine ⟨triOf (P.v 0) (P.v 1) (P.v 2) h, ?_, ?_, ?_⟩
  · have hcarQ : Q.carrier = P.carrier := by
      unfold ConvPoly.carrier; rw [hQv]
    exact (convPoly3_carrier _ _ _ h).symm.trans hcarQ
  · intro k
    rw [← convPoly3_angle]
    exact Erdos634.Laczkovich9z4.equilateral_angle Q hQs k
  · intro k
    fin_cases k <;> rfl

theorem angle_perm_of_congruent {T U : Tri} (h : T.Congruent U) :
    ∃ τ : Equiv.Perm (Fin 3), ∀ v, angleAt U (τ v) = angleAt T v := by
  let C : CongruentRegionDissection 1 :=
    { region := T.carrier
      tile := fun _ => T
      covers := Set.iUnion_const _
      interiors_disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
      model := U
      tiles_congruent := fun _ => h }
  obtain ⟨idx, -, hidx⟩ := exists_idx_both C
  exact ⟨idx 0, fun v => hidx 0 v⟩

theorem scale_ang (T : Tri) (r : ℝ) (hr : 0 < r) (k : Fin 3) :
    angleAt (scaleTri r hr.ne' T) k = angleAt T k := by
  unfold angleAt
  exact Erdos634.BeesonCor5.angle_scale T r hr (k + 1) k (k + 2) (by fin_cases k <;> decide) (by fin_cases k <;> decide)

theorem transport_explicit {N : ℕ} (D : CongruentDissection N) (T' : Tri)
    (h1 : ∠ (D.target.pts 0) (D.target.pts 1) (D.target.pts 2) = ∠ (T'.pts 0) (T'.pts 1) (T'.pts 2))
    (h2 : ∠ (D.target.pts 1) (D.target.pts 2) (D.target.pts 0) = ∠ (T'.pts 1) (T'.pts 2) (T'.pts 0)) :
    ∃ (r : ℝ) (hr : 0 < r) (φ : Plane ≃ Plane) (D' : CongruentDissection N),
      D'.target.carrier = T'.carrier ∧ D'.model.Congruent (scaleTri r hr.ne' D.model) ∧
        ∀ i k, (D'.tile i).pts k = φ ((D.tile i).pts k) := by
  obtain ⟨r, hr, hdist⟩ := Erdos634.LaczTransport.sim_of_angles D.target T' 0 1 2 (by decide) (by decide) (by decide) h1 h2
  set p : Plane := D.target.pts 0 with hp
  set hom := homothetyEquiv p r hr.ne' with hhom
  have hU : (mapTri hom D.target).Congruent T' := by
    refine Erdos634.SssCongruent.congruent_of_dist (fun i j => ?_)
    show dist (hom (D.target.pts i)) (hom (D.target.pts j)) = _
    rw [hhom, homothetyEquiv_dist, abs_of_pos hr, hdist]
  obtain ⟨f, σ, hf⟩ := hU
  let D₁ := scaleDissection p r hr.ne' D
  let g : Plane ≃ᵃⁱ[ℝ] Plane := f.toRealAffineIsometryEquiv
  refine ⟨r, hr, hom.toEquiv.trans g.toAffineEquiv.toEquiv, Erdos634.LaczTransport.isoCongruentDissection g D₁, ?_, ?_, ?_⟩
  · rw [Erdos634.LaczTransport.iso_target, mapTri_carrier]
    show g.toAffineEquiv '' (mapTri hom D.target).carrier = T'.carrier
    rw [← mapTri_carrier]
    simp only [Tri.carrier, mapTri]
    have hpts : (g.toAffineEquiv ∘ (hom ∘ D.target.pts)) = T'.pts ∘ σ := by
      funext k
      exact hf k
    rw [hpts, Function.Surjective.range_comp σ.surjective]
  · rw [Erdos634.LaczTransport.iso_model]
    refine Erdos634.SssCongruent.congruent_of_dist (fun i j => ?_)
    show dist (hom (D.model.pts i)) (hom (D.model.pts j)) = dist ((scaleTri r hr.ne' D.model).pts i)
      ((scaleTri r hr.ne' D.model).pts j)
    rw [hhom, homothetyEquiv_dist, scaleTri_pts, scaleTri_pts, dist_homothety]
  · intro i k
    rfl

theorem cntR_map {N : ℕ} (C C' : CongruentRegionDissection N) (idx : Fin N → Equiv.Perm (Fin 3)) (φ : Plane ≃ Plane)
    (hφ : ∀ i k, (C'.tile i).pts k = φ ((C.tile i).pts k)) (X : Plane) (l : Fin 3) :
    cntR C' idx (φ X) l = cntR C idx X l := by
  unfold cntR
  congr 1
  apply Finset.filter_congr
  intro p _
  rw [hφ, φ.apply_eq_iff_eq]

theorem localAngle_equi (T : Tri) (h : ∀ k, T.angleAt k = Real.pi / 3) (X : Plane) :
    ∃ r : ℚ, T.localAngle X = (r : ℝ) * Real.pi := by
  obtain ⟨n, hn⟩ := Erdos634.Draft.Wk40.localAngle_decomp T X
  refine ⟨(∑ v : Fin 3, if T.pts v = X then (1 / 3 : ℚ) else 0) + n, ?_⟩
  rw [hn]
  push_cast
  rw [add_mul, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  have hv : angleAt T v = Real.pi / 3 := h v
  by_cases hc : T.pts v = X
  · simp only [hc, if_true]
    push_cast
    rw [hv]; ring
  · simp [hc]

end Erdos634.Draft.Wk40
