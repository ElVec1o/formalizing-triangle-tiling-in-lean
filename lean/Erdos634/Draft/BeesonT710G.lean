import Mathlib
import Erdos634.Draft.BeesonT710E

/-!
# Beeson 1206.1974v7 Theorem 7.10 (iv): the isosceles triangle with base angles `π/6` is `6k²`-tiled by the `(π/3, π/6, π/2)` tile

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974v7, Theorem 7.10 (iv), Fig. 5), Beeson-Rosu, Zhang, Laczkovich, Herdt.
Formalization debt, not progress on the /goal outcomes.

Coordinates (`s = sqrt 3 · t`, `a = k s`, `u = k t`): the right triangle `H = (0,0),(a,0),(0,3u)` (angles `π/6` at `(0,3u)`, `π/3` at `(a,0)`) is the union of
`P1 = (0,0),(a,0),(0,u)`, `P2 = M,(0,3u),(0,u)` and `P3 = M,(a,0),(0,u)`, `M = (a/2, 3u/2)`; each `Pi` is the right triangle with legs `a = ks`, `u = kt`, i.e. the
`k`-ladder of the tile with legs `s, t`.  So `H` has `3k²` tiles, and gluing the mirror image gives the `(π/6, π/6, 2π/3)` triangle `ISO(a, 3u)` in `6k²` tiles.
-/

namespace Erdos634.Draft.BeesonT710

open Erdos634.Geometry Erdos634.CertCoord Erdos634.MirrorGauge Erdos634.AreaDet Erdos634.Subdivision MeasureTheory

/-- `combine2` with an affine separating line `f = c0`. -/
noncomputable def combine2c {M1 M2 : ℕ} (H S1 S2 : Tri) (D1 : CongruentDissection M1) (D2 : CongruentDissection M2)
    (h1 : D1.target = S1) (h2 : D2.target = S2) (hmod : D2.model = D1.model)
    (hs1 : S1.carrier ⊆ H.carrier) (hs2 : S2.carrier ⊆ H.carrier)
    (f : Plane →ₗ[ℝ] ℝ) (c0 : ℝ) (hf : f ≠ 0) (hf1 : ∀ y ∈ S1.carrier, f y ≤ c0)
    (hf2 : ∀ y ∈ S2.carrier, (-f) y ≤ -c0)
    (hvol : volume S1.carrier + volume S2.carrier = volume H.carrier) : CongruentDissection (M1 + M2) where
  toDissection := ConvexCover.ofCertificate H (Fin.append D1.tile D2.tile)
    (by
      intro n
      refine Fin.addCases (fun i => ?_) (fun i => ?_) n
      · rw [Fin.append_left]; exact (h1 ▸ tile_sub_target D1.toDissection i).trans hs1
      · rw [Fin.append_right]; exact (h2 ▸ tile_sub_target D2.toDissection i).trans hs2)
    (by
      have hneg : (-f) ≠ 0 := fun h => hf (neg_eq_zero.mp h)
      have p1 : ∀ i, ∀ z ∈ interior (D1.tile i).carrier, f z < c0 := fun i z hz =>
        Tri.interior_lt_of_le (D1.tile i) f c0 hf (fun y hy => hf1 y ((h1 ▸ tile_sub_target D1.toDissection i) hy)) hz
      have p2 : ∀ i, ∀ z ∈ interior (D2.tile i).carrier, (-f) z < -c0 := fun i z hz =>
        Tri.interior_lt_of_le (D2.tile i) (-f) (-c0) hneg (fun y hy => hf2 y ((h2 ▸ tile_sub_target D2.toDissection i) hy)) hz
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

end Erdos634.Draft.BeesonT710
