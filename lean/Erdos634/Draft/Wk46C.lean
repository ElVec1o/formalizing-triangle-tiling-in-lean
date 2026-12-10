import Mathlib
import Erdos634.Draft.Wk46B
import Erdos634.Draft.Wk42C
import Erdos634.Draft.Wk45G

/-!
# Wk46C: Theorem 14 applied to the similar copy `P' = E(P)` (2026-11-26)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 14 and Theorem 20 (ii), p. 292-294), Beeson-Zhang (corpus machinery).

The printed proof of Theorem 20 (ii) says "by Theorem 14, `F_Delta` is an algebraic extension of `F_P`" where `F_P` is the field of the similar copy `P'` with two rational vertices (Definition 18).
Theorem 14 (`Wk45G.thm14_convex`) is stated for `F0c P` (the field of the vertex coordinates of the polygon it is applied to), so it must be applied to the COPY `P' = E(P)` with the transported tiling:
* `mapSimRD D E hE : SimRD N` is the transported dissection (same model, tiles `E(tile i)`, region `E '' D.region`).
* `model_cot_alg`: for `D.region = P.carrier` and `E` a similarity, every `cot (angle l of the model)` is algebraic over `FPoly P E` (`Wk42C.FPoly`, the field of the vertex coordinates of `E(P)`).
Witness: Wk46F (the 9-tile triangle with `E = id`).
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.DissectionMap
open Erdos634.Laczkovich9z3 (IsSim)
open Erdos634.Draft.LaczFormal.Thm21 (ConvPoly cross2)
open Erdos634.Draft.LaczFormal.RG (SimRD)
open Erdos634.Laczkovich.L1990A (lcot)
open Erdos634.Draft.Wk42C (FPoly)
open Erdos634.Draft.Wk45F (F0c)

namespace Erdos634.Draft.Wk46C

/-- the dissection transported by a similarity, as a `SimRD` with the same model -/
noncomputable def mapSimRD {N : ℕ} (D : SimRD N) {r : ℝ} (E : Plane ≃ᵃ[ℝ] Plane) (hE : IsSim r E) : SimRD N where
  toRegionDissection := mapRegionDissection E D.toRegionDissection
  model := D.model
  angles_match := fun i => by
    obtain ⟨σ, hσ⟩ := D.angles_match i
    refine ⟨σ, fun v => ?_⟩
    rw [mapRegionDissection_tile]
    show D.model.angleAt (σ v) = (mapTri E (D.tile i)).angleAt v
    rw [Erdos634.Draft.Wk42B.angleAt_mapTri_sim E hE, hσ v]

theorem mapSimRD_region {N : ℕ} (D : SimRD N) {r : ℝ} (E : Plane ≃ᵃ[ℝ] Plane) (hE : IsSim r E) :
    (mapSimRD D E hE).region = E '' D.region := rfl

theorem mapSimRD_model {N : ℕ} (D : SimRD N) {r : ℝ} (E : Plane ≃ᵃ[ℝ] Plane) (hE : IsSim r E) :
    (mapSimRD D E hE).model = D.model := rfl

/-- the field of the copy `E(P)` is the field `F0c` of the polygon `convMap P hE` -/
theorem FPoly_eq_F0c {M : ℕ} [NeZero M] (P : ConvPoly M) {r : ℝ} (E : Plane ≃ᵃ[ℝ] Plane) (hE : IsSim r E) :
    F0c (Erdos634.Draft.Wk46B.convMap P hE) = FPoly P E := by
  unfold F0c FPoly
  rw [Erdos634.Draft.Wk46B.range_convMap P hE]

/-- **Theorem 14 for the similar copy**: the cotangents of the angles of `Delta` are algebraic over `F_P` (the vertex field of `E(P)`) -/
theorem model_cot_alg {N M : ℕ} [NeZero M] (D : SimRD N) (P : ConvPoly M) (hreg : D.region = P.carrier)
    {r : ℝ} (E : Plane ≃ᵃ[ℝ] Plane) (hE : IsSim r E) :
    ∀ l : Fin 3, IsAlgebraic (FPoly P E) (lcot (D.model.angleAt l)) := by
  intro l
  have hreg' : (mapSimRD D E hE).region = (Erdos634.Draft.Wk46B.convMap P hE).carrier := by
    rw [Erdos634.Draft.Wk46B.carrier_convMap P E hE, mapSimRD_region, hreg]
  have h := Erdos634.Draft.Wk45G.thm14_convex (Erdos634.Draft.Wk46B.convMap P hE) (mapSimRD D E hE) hreg' l
  rw [FPoly_eq_F0c P E hE, mapSimRD_model] at h
  exact h

end Erdos634.Draft.Wk46C

#print axioms Erdos634.Draft.Wk46C.model_cot_alg
