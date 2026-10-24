import Erdos634.Draft.LaczPathParityC29
import Erdos634.DissectionMap

/-!
# Path parity, chunk C30: transport of a dissection along an affine equivalence; the shear (NOTE, UNAUDITED)
Credit: Beeson (Lemma 12), Laczkovich, Beeson-Zhang.  Dual adjacency and the interior-vertex tile counts transport; the shear
`(x, y) -> (x + s y, y)` is an affine equivalence changing the abscissa to `x + s y`.
-/

open scoped Classical

namespace Erdos634.Draft.LaczPathParityC

open Erdos634.Geometry Erdos634.DissectionMap Erdos634.Draft.LaczPathParityB Erdos634.Draft.LaczFormal.Graph

noncomputable def shearL (s : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun v := !₂[v 0 + s * v 1, v 1]
  map_add' a b := by ext k; fin_cases k <;> simp <;> ring
  map_smul' c a := by ext k; fin_cases k <;> simp <;> ring

noncomputable def shear (s : ℝ) : Plane ≃ᵃ[ℝ] Plane :=
  (LinearEquiv.ofLinear (shearL s) (shearL (-s))
    (by ext v k; fin_cases k <;> simp [shearL] <;> ring)
    (by ext v k; fin_cases k <;> simp [shearL] <;> ring)).toAffineEquiv

theorem shear_apply0 (s : ℝ) (P : Plane) : (shear s P) 0 = P 0 + s * P 1 := by
  simp [shear, shearL]

theorem dualAdj_map {N : ℕ} (e : Plane ≃ᵃ[ℝ] Plane) (D : Dissection N) {i j : Fin N} (h : DualAdj D i j) :
    DualAdj (mapDissection e D) i j := by
  obtain ⟨hij, P, Q, hPQ, hseg⟩ := h
  refine ⟨hij, e P, e Q, fun h => hPQ (e.injective h), ?_⟩
  rw [mapDissection_tile, mapDissection_tile, mapTri_carrier, mapTri_carrier]
  have : segment ℝ (e P) (e Q) = e '' segment ℝ P Q := by
    have := image_segment ℝ e.toAffineMap P Q
    exact this.symm
  rw [this]
  exact (Set.image_mono hseg).trans (Set.image_inter_subset _ _ _)

theorem hEven_map {N : ℕ} (e : Plane ≃ᵃ[ℝ] Plane) (D : Dissection N)
    (hF : ∀ V : Plane, V ∈ interior D.target.carrier → (∃ i k, (D.tile i).pts k = V) → Even (Fintype.card (AtV D V))) :
    ∀ V ∈ cornerPts (mapDissection e D), V ∈ interior (mapDissection e D).target.carrier →
      Even (Fintype.card (AtV (mapDissection e D) V)) := by
  intro V' hV' hint
  obtain ⟨m, -, hm⟩ := Finset.mem_biUnion.mp hV'
  obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hm
  have hcont : Continuous e := AffineEquiv.continuous_of_finiteDimensional e
  have hcont' : Continuous e.symm := AffineEquiv.continuous_of_finiteDimensional e.symm
  let eh : Plane ≃ₜ Plane := ⟨e.toEquiv, hcont, hcont'⟩
  have himg : ∀ S : Set Plane, interior (e '' S) = e '' interior S := fun S => (eh.image_interior S).symm
  set V := (D.tile m).pts k with hV
  have hV'e : V' = e V := by rw [← hk]; rfl
  have hint' : V ∈ interior D.target.carrier := by
    rw [mapDissection_target, mapTri_carrier, himg] at hint
    rw [hV'e] at hint
    exact (e.injective.mem_set_image).1 hint
  have := hF V hint' ⟨m, k, rfl⟩
  rw [hV'e]
  have hcard : Fintype.card (AtV (mapDissection e D) (e V)) = Fintype.card (AtV D V) := by
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro i
    rw [mapDissection_tile, mapTri_carrier]
    exact e.injective.mem_set_image
  rw [hcard]; exact this

end Erdos634.Draft.LaczPathParityC

#print axioms Erdos634.Draft.LaczPathParityC.hEven_map
