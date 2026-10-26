import Erdos634.Draft.L95CGenKit
import Erdos634.Draft.L95CMirror

/-!
# L95C Smul: scaling a coordinate dissection about the origin (Stage C2 bridge, step (a), 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
`sm ρ p = ρ • p` on coordinate pairs; `D3_sm`, `dsq_sm`; `tri_sm` is the triangle with scaled vertices; `carrier_tri_sm` identifies its carrier with the image of the
carrier under `z ↦ ρ • z`; `tiling_smul` transports cover and pairwise interior-disjointness along the homeomorphism `Homeomorph.smulOfNeZero`.
-/

namespace Erdos634.L95C

open Erdos634.Geometry Erdos634.CertCoord Erdos634.L95C.Gen

def sm (ρ : ℝ) (p : P2) : P2 := (ρ * p.1, ρ * p.2)

theorem D3_sm (ρ : ℝ) (p q r : P2) : D3 (sm ρ p) (sm ρ q) (sm ρ r) = ρ ^ 2 * D3 p q r := by
  simp only [D3, det3, sm]; ring

theorem dsq_sm (ρ : ℝ) (p q : P2) : dsq (sm ρ p) (sm ρ q) = ρ ^ 2 * dsq p q := by
  simp only [dsq, sm]; ring

theorem pt_sm (ρ : ℝ) (p : P2) : pt (sm ρ p) = ρ • pt p := by
  ext i
  fin_cases i <;> simp [pt, sm, mkPt_zero, mkPt_one]

theorem tri_sm_pos {ρ : ℝ} (hρ : ρ ≠ 0) {p q r : P2} (h : 0 < D3 p q r) : 0 < D3 (sm ρ p) (sm ρ q) (sm ρ r) := by
  rw [D3_sm]; positivity

theorem carrier_tri_sm {ρ : ℝ} (hρ : ρ ≠ 0) {p q r : P2} (h : 0 < D3 p q r) :
    (tri (sm ρ p) (sm ρ q) (sm ρ r) (tri_sm_pos hρ h)).carrier = (fun z => ρ • z) '' (tri p q r h).carrier := by
  rw [carrier_tri, carrier_tri, pt_sm, pt_sm, pt_sm]
  set f : Plane →ᵃ[ℝ] Plane := (ρ • (LinearMap.id : Plane →ₗ[ℝ] Plane)).toAffineMap with hfdef
  have hf : ∀ z, f z = ρ • z := fun z => by simp [hfdef]
  have h := AffineMap.image_convexHull f {pt p, pt q, pt r}
  have e1 : (fun z : Plane => ρ • z) '' convexHull ℝ {pt p, pt q, pt r} = f '' convexHull ℝ {pt p, pt q, pt r} := by
    congr 1
  rw [e1, h]
  congr 1
  simp only [Set.image_insert_eq, Set.image_singleton, hf]

theorem tiling_smul {ι : Type*} {ρ : ℝ} (hρ : ρ ≠ 0) (S : ι → Set Plane) (T : Set Plane)
    (hcov : (⋃ i, S i) = T) (hdisj : Pairwise fun i j => Disjoint (interior (S i)) (interior (S j))) :
    (⋃ i, (fun z => ρ • z) '' S i) = (fun z => ρ • z) '' T ∧
      Pairwise fun i j => Disjoint (interior ((fun z => ρ • z) '' S i)) (interior ((fun z => ρ • z) '' S j)) :=
  tiling_image (Homeomorph.smulOfNeZero ρ hρ) S T hcov hdisj

end Erdos634.L95C
#print axioms Erdos634.L95C.tiling_smul
