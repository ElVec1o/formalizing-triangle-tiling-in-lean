import Erdos634.Draft.L95CL22Gen

/-!
# L95C Mirror: orientation-independence of the Lemma 2.2(ii),(iii) dissections (Stage A-fix2, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Lemma 2.2), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
The generic theorems `lemma22ii_all_angles`, `lemma22iii_all_angles` are stated for the counterclockwise orientation (base on the positive x-axis, trapezoid above).
`tiling_image` transports a cover-and-interior-disjointness statement along ANY homeomorphism of the plane (in particular any isometry, reflections included);
`lemma22ii_mirror`, `lemma22iii_mirror` apply it, so every placement of the trapezoid, mirror images included, is dissected into the same pieces.
-/

namespace Erdos634.L95C

open Erdos634.Geometry Erdos634.L95C.Gen

theorem tiling_image {ι : Type*} (φ : Plane ≃ₜ Plane) (S : ι → Set Plane) (T : Set Plane)
    (hcov : (⋃ i, S i) = T) (hdisj : Pairwise fun i j => Disjoint (interior (S i)) (interior (S j))) :
    (⋃ i, φ '' S i) = φ '' T ∧
      Pairwise fun i j => Disjoint (interior (φ '' S i)) (interior (φ '' S j)) := by
  refine ⟨by rw [← hcov, Set.image_iUnion], ?_⟩
  intro i j hij
  rw [← φ.image_interior, ← φ.image_interior]
  exact (Set.disjoint_image_iff φ.injective).mpr (hdisj hij)

theorem lemma22ii_mirror (α β p q : ℝ) (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < Real.pi) (hp : 0 < p) (hq : 0 < q)
    (hcond : q * Real.sin β / Real.sin α < p - q * Real.sin (α + 2 * β) / Real.sin β) (φ : Plane ≃ₜ Plane) :
    ∃ P : L22.Par, P.sa = Real.sin α ∧ P.sb = Real.sin β ∧
      (⋃ i, φ '' (L22.L22_tl P i).carrier) = φ '' (L22.L22_K P) ∧
      Pairwise fun i j => Disjoint (interior (φ '' (L22.L22_tl P i).carrier)) (interior (φ '' (L22.L22_tl P j).carrier)) := by
  obtain ⟨P, h1, -, h3, -, -, -, ⟨hc, hd⟩, -⟩ := L22.lemma22ii_all_angles α β p q hα hβ hαβ hp hq hcond
  exact ⟨P, h1, h3, tiling_image φ _ _ hc hd⟩

theorem lemma22iii_mirror (α β p0 q0 : ℝ) (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < Real.pi) (hq0 : 0 < q0)
    (hp' : 0 < p0 - q0 * Real.sin α / Real.sin (α + β))
    (hcond : (q0 * Real.sin β / Real.sin (α + β)) * Real.sin β / Real.sin α <
      (p0 - q0 * Real.sin α / Real.sin (α + β)) - (q0 * Real.sin β / Real.sin (α + β)) * Real.sin (α + 2 * β) / Real.sin β)
    (φ : Plane ≃ₜ Plane) :
    ∃ P : L22.Par, P.sa = Real.sin α ∧ P.sb = Real.sin β ∧
      (⋃ i, φ '' (L22.L22I_tl P i).carrier) = φ '' (L22.L22I_K P) ∧
      Pairwise fun i j => Disjoint (interior (φ '' (L22.L22I_tl P i).carrier)) (interior (φ '' (L22.L22I_tl P j).carrier)) := by
  obtain ⟨P, h1, -, h3, -, -, -, ⟨hc, hd⟩, -⟩ := L22.lemma22iii_all_angles α β p0 q0 hα hβ hαβ hq0 hp' hcond
  exact ⟨P, h1, h3, tiling_image φ _ _ hc hd⟩

end Erdos634.L95C
#print axioms Erdos634.L95C.lemma22ii_mirror
#print axioms Erdos634.L95C.lemma22iii_mirror
