import Erdos634.Draft.L95CLemma22Rat

/-!
# L95C MirrorIso: the orientation (mirror) corollary of Lemma 2.2 (ii), (iii) with ISOMETRIES (audit fix G2, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Lemma 2.2), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
`L95CMirror.lemma22ii_mirror` / `lemma22iii_mirror` quantify over arbitrary homeomorphisms and keep only cover + disjointness: they are TOPOLOGICAL statements (true of every tiling); they have no consumer.
The statements with content are here: the image of a rational similar dissection under any isometry of the plane (reflections included) is again one (`RatSimDiss.isometry`), so the trapezoids of
`lemma22ii_rat` / `lemma22iii_rat` are rational similar dissections in both orientations.
-/

namespace Erdos634.L95C.Strips

open Erdos634.Geometry Erdos634.LaczL22 Erdos634.LaczL35 Erdos634.L95C.Gen Erdos634.CertCoord Erdos634.L95C

theorem RatSimDiss.isometry {Δ : Tri} {S : Set Plane} (h : RatSimDiss Δ S) (φ : Plane ≃ᵢ Plane) :
    RatSimDiss Δ (φ '' S) := by
  obtain ⟨ι, fι, t, hc, hd, hr⟩ := h
  let e : Plane ≃ᵃ[ℝ] Plane := φ.toRealAffineIsometryEquiv.toAffineEquiv
  have he : ∀ z, e z = φ z := fun z => rfl
  refine ⟨ι, fι, fun i => Erdos634.DissectionMap.mapTri e (t i), ?_, ?_, ?_⟩
  · simp only [Erdos634.DissectionMap.mapTri_carrier]
    rw [← Set.image_iUnion, hc]
    ext z; simp [he]
  · intro i j hij
    exact Erdos634.DissectionMap.mapTri_interiors_disjoint e (hd i j hij)
  · intro i
    obtain ⟨hrat, ρ, hρ, f0, σ, hf⟩ := hr i
    refine ⟨?_, ρ, hρ, φ.symm.trans f0, σ, fun k => ?_⟩
    · intro j k
      obtain ⟨q, hq⟩ := hrat j k
      refine ⟨q, ?_⟩
      show dist (e ((t i).pts j)) (e ((t i).pts k)) = q
      rw [he, he, φ.dist_eq]; exact hq
    · show f0 (φ.symm (e ((t i).pts k))) = _
      have : φ.symm (e ((t i).pts k)) = (t i).pts k := by rw [he]; simp
      rw [this]; exact hf k

theorem lemma22ii_rat_iso (R : RTri) (p q : ℚ) (hp : 0 < p) (hq : 0 < q)
    (hDC : (q : ℝ) * Real.sin (vang R.Δ 0 + 2 * vang R.Δ 1) < p * Real.sin (vang R.Δ 1)) (φ : Plane ≃ᵢ Plane) :
    RatSimDiss R.Δ (φ '' (QuadSet (0, 0) (p * Real.sin (vang R.Δ 0) * Real.sin (vang R.Δ 1), 0)
        (p * Real.sin (vang R.Δ 0) * Real.sin (vang R.Δ 1) - q * (Real.sin (vang R.Δ 0) * Real.sin (vang R.Δ 1) * Real.cos (vang R.Δ 0 + vang R.Δ 1)),
          q * (Real.sin (vang R.Δ 0) * Real.sin (vang R.Δ 1) * Real.sin (vang R.Δ 0 + vang R.Δ 1)))
        (Real.sin (vang R.Δ 0) * q * Real.sin (vang R.Δ 0 + vang R.Δ 1) * Real.cos (vang R.Δ 1),
          q * (Real.sin (vang R.Δ 0) * Real.sin (vang R.Δ 1) * Real.sin (vang R.Δ 0 + vang R.Δ 1))))) :=
  RatSimDiss.isometry (lemma22ii_rat R p q hp hq hDC) φ

theorem lemma22iii_rat_iso (R : RTri) (p0 q0 : ℚ) (hp0 : 0 < p0) (hq0 : 0 < q0)
    (hDC : 2 * (q0 : ℝ) * Real.cos (vang R.Δ 1) < p0) (φ : Plane ≃ᵢ Plane) :
    RatSimDiss R.Δ (φ '' (QuadSet (0, 0) (p0 * Real.sin (vang R.Δ 0) * Real.sin (vang R.Δ 1), 0)
        (p0 * Real.sin (vang R.Δ 0) * Real.sin (vang R.Δ 1) - q0 * Real.sin (vang R.Δ 0) * Real.sin (vang R.Δ 1) * Real.cos (vang R.Δ 1),
          q0 * Real.sin (vang R.Δ 0) * Real.sin (vang R.Δ 1) * Real.sin (vang R.Δ 1))
        (q0 * Real.sin (vang R.Δ 0) * Real.sin (vang R.Δ 1) * Real.cos (vang R.Δ 1),
          q0 * Real.sin (vang R.Δ 0) * Real.sin (vang R.Δ 1) * Real.sin (vang R.Δ 1)))) :=
  RatSimDiss.isometry (lemma22iii_rat R p0 q0 hp0 hq0 hDC) φ

end Erdos634.L95C.Strips
#print axioms Erdos634.L95C.Strips.lemma22ii_rat_iso
#print axioms Erdos634.L95C.Strips.lemma22iii_rat_iso
