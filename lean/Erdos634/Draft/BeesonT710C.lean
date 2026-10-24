import Mathlib
import Erdos634.Draft.BeesonT710B

/-!
# Beeson 1206.1974v7 Theorem 7.10, construction half, part C: combining two dissections inside a triangle

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974v7, Theorem 7.10), Beeson-Rosu, Zhang, Laczkovich, Herdt.
`combine2`: two congruent dissections (same model) of triangles `S1, S2 ⊆ H` separated by a line, whose areas add up to the area of `H`,
make a congruent dissection of `H`.  `cdLadder`: the `k²` ladder as a `CongruentDissection` with a prescribed model.
-/

namespace Erdos634.Draft.BeesonT710

open Erdos634.Geometry Erdos634.CertCoord Erdos634.MirrorGauge Erdos634.AreaDet Erdos634.Subdivision MeasureTheory

theorem tile_sub_target {M : ℕ} (D : Dissection M) (i : Fin M) : (D.tile i).carrier ⊆ D.target.carrier := by
  rw [← D.covers]; exact Set.subset_iUnion (fun i => (D.tile i).carrier) i

/-- **Two separated congruent dissections inside `H` whose areas fill `H`.** -/
noncomputable def combine2 {M1 M2 : ℕ} (H S1 S2 : Tri) (D1 : CongruentDissection M1) (D2 : CongruentDissection M2)
    (h1 : D1.target = S1) (h2 : D2.target = S2) (hmod : D2.model = D1.model)
    (hs1 : S1.carrier ⊆ H.carrier) (hs2 : S2.carrier ⊆ H.carrier)
    (f : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0) (hf1 : ∀ y ∈ S1.carrier, f y ≤ 0) (hf2 : ∀ y ∈ S2.carrier, (-f) y ≤ 0)
    (hvol : volume S1.carrier + volume S2.carrier = volume H.carrier) : CongruentDissection (M1 + M2) where
  toDissection := ConvexCover.ofCertificate H (Fin.append D1.tile D2.tile)
    (by
      intro n
      refine Fin.addCases (fun i => ?_) (fun i => ?_) n
      · rw [Fin.append_left]; exact (h1 ▸ tile_sub_target D1.toDissection i).trans hs1
      · rw [Fin.append_right]; exact (h2 ▸ tile_sub_target D2.toDissection i).trans hs2)
    (by
      have hneg : (-f) ≠ 0 := fun h => hf (neg_eq_zero.mp h)
      have p1 : ∀ i, ∀ z ∈ interior (D1.tile i).carrier, f z < 0 := fun i z hz =>
        Tri.interior_lt_of_le (D1.tile i) f 0 hf (fun y hy => hf1 y ((h1 ▸ tile_sub_target D1.toDissection i) hy)) hz
      have p2 : ∀ i, ∀ z ∈ interior (D2.tile i).carrier, (-f) z < 0 := fun i z hz =>
        Tri.interior_lt_of_le (D2.tile i) (-f) 0 hneg (fun y hy => hf2 y ((h2 ▸ tile_sub_target D2.toDissection i) hy)) hz
      intro i j hij
      induction i using Fin.addCases with
      | left a =>
        induction j using Fin.addCases with
        | left b =>
          simp only [Fin.append_left]
          exact D1.interiors_disjoint (fun h => hij (by rw [h]))
        | right b =>
          simp only [Fin.append_left, Fin.append_right]
          exact Set.disjoint_left.mpr (fun z hz1 hz2 => by
            have a1 := p1 a z hz1; have a2 := p2 b z hz2
            simp only [LinearMap.neg_apply] at a2; linarith)
      | right a =>
        induction j using Fin.addCases with
        | left b =>
          simp only [Fin.append_left, Fin.append_right]
          exact Set.disjoint_left.mpr (fun z hz1 hz2 => by
            have a1 := p1 b z hz2; have a2 := p2 a z hz1
            simp only [LinearMap.neg_apply] at a2; linarith)
        | right b =>
          simp only [Fin.append_right]
          exact D2.interiors_disjoint (fun h => hij (by rw [h])))
    (by
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      have e1 := Dissection.volume_target D1.toDissection
      have e2 := Dissection.volume_target D2.toDissection
      have h1' : D1.toDissection.target = S1 := h1
      have h2' : D2.toDissection.target = S2 := h2
      rw [h1'] at e1; rw [h2'] at e2
      rw [← e1, ← e2]; exact hvol)
  model := D1.model
  tiles_congruent := by
    intro n
    refine Fin.addCases (fun i => ?_) (fun i => ?_) n
    · show (Fin.append D1.tile D2.tile (Fin.castAdd M2 i)).Congruent _
      rw [Fin.append_left]; exact D1.tiles_congruent i
    · show (Fin.append D1.tile D2.tile (Fin.natAdd M1 i)).Congruent _
      rw [Fin.append_right]; rw [← hmod]; exact D2.tiles_congruent i

/-- The `k²` ladder subdivision of a tile `T`, as a congruent dissection with model `model`, when `model ≅ T`. -/
noncomputable def cdLadder (T model : Tri) (hc : model.Congruent T) (k : ℕ) (hk : 0 < k) : CongruentDissection (k * k) where
  toDissection := ladderT T k hk
  model := model
  tiles_congruent := fun n => (hc.trans (ladderT_congr T k hk n)).symm

end Erdos634.Draft.BeesonT710
