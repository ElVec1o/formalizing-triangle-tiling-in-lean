import Erdos634.Draft.Wk58L3

/-!
# Wk58M: `regular_dissection_of_A`: a set `A` with the fan/parallelogram structure has a regular congruent dissection (DCG 48 (2012), Theorem 2.1 (v) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 335, Fig. 1).

`FanData.regular_dissection_of_A`: `assemble_regular` and `cover_A` combined: for a set `A` satisfying the abstract hypotheses of `cover_A` there is a `CongruentRegionDissection` with
model `M0`, region exactly `A`, and `RegularPQ`.  What remains for (v) is to verify these hypotheses (and the Gram data of the parallelogram frame) for the carrier of `P : ConvPoly (2k)`.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.CertCoord Erdos634.Draft.Wk36

namespace Erdos634.Draft.Wk58

namespace FanData
variable {k : ℕ} (F : FanData k)

theorem regular_dissection_of_A (A : Set Plane) (hAc : Convex ℝ A) (S : Plane) (hψA : ∀ y ∈ A, S - y ∈ A)
    (hZA : ∀ j ≤ k, F.Z j ∈ A) (hEA : F.E ∈ A) (p m : ℕ) (hp : 1 ≤ p) (hm : 1 ≤ m) (xa xc : Plane) (hK : 0 < cross2 xa xc)
    (hu : ‖xa‖ = dist (F.M0.pts 1) (F.M0.pts 2)) (hw : ‖xc‖ = dist (F.M0.pts 1) (F.M0.pts 0))
    (huw : ‖xa - xc‖ = dist (F.M0.pts 2) (F.M0.pts 0))
    (hP : F.Z k = F.Z 0 + (p : ℝ) • xa) (hS : S = F.Z 0 + F.Z k + (m : ℝ) • xc)
    (hside : ∀ x ∈ A, ∀ i < k, 0 ≤ cross2 (F.Z (i + 1) - F.Z i) (x - F.Z i))
    (hedge1 : ∀ x ∈ A, 0 ≤ cross2 xc (x - F.Z k)) (hedge2 : ∀ x ∈ A, 0 ≤ cross2 (-xc) (x - (S - F.Z k))) :
    ∃ (N : ℕ) (C : CongruentRegionDissection N), C.model = F.M0 ∧ C.region = A ∧ RegularPQ C := by
  have hcx := F.cx_neg hp hK hP
  obtain ⟨N, C, hm0, hr, hreg⟩ := F.assemble_regular S p m hp hm xa xc hK hu hw huw hP hS hcx.le
  refine ⟨N, C, hm0, ?_, hreg⟩
  rw [hr]
  exact (F.cover_A A hAc S hψA hZA hEA p m hp hm xa xc hK hP hS hside hedge1 hedge2).symm

end FanData

end Erdos634.Draft.Wk58

#print axioms Erdos634.Draft.Wk58.FanData.regular_dissection_of_A
