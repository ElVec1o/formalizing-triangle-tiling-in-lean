import Mathlib
import Erdos634.Draft.LaczFormalDM140T51f3
import Erdos634.Draft.LaczFormalBZL7d5b
import Erdos634.Draft.LaczFormalRGWalk2

/-!
# Laczkovich, Discrete Math. 140 (1995) Thm 5.1, ingredient C2 (triangle form): `coords_tri`

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Thm 2; DM 140 (1995) Thm 5.1), Beeson-Zhang.

`coords_tri`: let `R` be a `RegionDissection` of the triangle `T` (`R.region = T.carrier`) whose tiles satisfy `hS` (sides of each tile `DirRel S`,
as for dissections into similar triangles, `L23Y.hS_similar`).  If the side `T.pts 0 T.pts 1` is horizontal and all vertex coordinates of `T`
lie in `cotFieldS S`, then every tile-vertex coordinate lies in `cotFieldS S`.  The extremal abscissas/ordinates of the tile vertices are
those of `T` (the target's vertices are tile vertices, `poly_vertex_is_tile_vertex`).
Witness: `coords_tri_witness` (the one-tile dissection of `(0,0),(1,0),(0,1)`).
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection Erdos634.Laczkovich.L1990G Erdos634.Laczkovich.L1990H
  Erdos634.Laczkovich.L1990R Erdos634.Laczkovich.L23W Erdos634.RegionWitness Erdos634.Draft.LaczFormal.RG

namespace Erdos634.Draft.LaczFormal.T51f4

variable {N : ℕ}

theorem base_seg_frontier' {K : Set Plane} (hK : IsClosed K) (hc : Convex ℝ K) {c : ℝ} (hy : ∀ z ∈ K, c ≤ z 1)
    {x y : Plane} (hx : x ∈ K) (hy' : y ∈ K) (hx1 : x 1 = c) (hy1 : y 1 = c) :
    segment ℝ x y ⊆ frontier K := by
  intro z hz
  have hzK : z ∈ K := hc.segment_subset hx hy' hz
  have hz1 : z 1 = c := by
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
    simp only [PiLp.add_apply, PiLp.smul_apply, hx1, hy1, smul_eq_mul]
    have : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
    exact this
  refine frontier_of_escape hK hzK (fun ε hε => ?_)
  refine ⟨z - (ε / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ), ?_, ?_⟩
  · rw [dist_eq_norm]; simp [norm_smul, abs_of_pos hε]; linarith
  · intro hmem
    have := hy _ hmem
    simp [PiLp.sub_apply, hz1] at this
    linarith

theorem carrier_ge (T : Tri) (v : Fin 2) (lo : ℝ) (h : ∀ k, lo ≤ T.pts k v) : ∀ z ∈ T.carrier, lo ≤ z v := by
  intro z hz
  have : T.carrier ⊆ {z : Plane | lo ≤ z v} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨k, rfl⟩; exact h k
    · exact convex_halfSpace_ge (f := fun z : Plane => z v) ⟨fun a b => by simp, fun r a => by simp⟩ lo
  exact this hz

theorem carrier_le (T : Tri) (v : Fin 2) (hi : ℝ) (h : ∀ k, T.pts k v ≤ hi) : ∀ z ∈ T.carrier, z v ≤ hi := by
  intro z hz
  have : T.carrier ⊆ {z : Plane | z v ≤ hi} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨k, rfl⟩; exact h k
    · exact convex_halfSpace_le (f := fun z : Plane => z v) ⟨fun a b => by simp, fun r a => by simp⟩ hi
  exact this hz

theorem vertex_is_tile_vertex (R : RegionDissection N) (T : Tri) (hreg : R.region = T.carrier) (j : Fin 3) :
    ∃ i k, (R.tile i).pts k = T.pts j := by
  obtain ⟨P, hPc, τ, -, hτv⟩ := exists_convpoly_of_tri' T
  have hreg' : R.region = P.carrier := hreg.trans hPc.symm
  obtain ⟨i, k, h⟩ := poly_vertex_is_tile_vertex R P hreg' (τ.symm j)
  exact ⟨i, k, by rw [h, hτv, Equiv.apply_symm_apply]⟩

theorem tile_vertex_mem (R : RegionDissection N) (T : Tri) (hreg : R.region = T.carrier) (i : Fin N) (k : Fin 3) :
    (R.tile i).pts k ∈ T.carrier := by
  rw [← hreg, ← R.covers]
  exact Set.mem_iUnion.mpr ⟨i, subset_convexHull ℝ _ ⟨k, rfl⟩⟩

theorem coords_tri (R : RegionDissection N) (S : Set ℝ)
    (hS : ∀ i k l, DirRel S (side (R.tile i) k) (side (R.tile i) l)) (T : Tri) (hreg : R.region = T.carrier)
    (hbase : (T.pts 1 - T.pts 0) 1 = 0) (hup : T.pts 0 1 ≤ T.pts 2 1) (hF : ∀ k v, T.pts k v ∈ cotFieldS S)
    (i : Fin N) (k : Fin 3) (v : Fin 2) : (R.tile i).pts k v ∈ cotFieldS S := by
  classical
  have hne : T.pts 0 ≠ T.pts 1 := fun h => by
    have := T.indep.injective h; exact absurd this (by decide)
  have h10 : T.pts 1 1 = T.pts 0 1 := by
    have : T.pts 1 1 - T.pts 0 1 = 0 := by simpa using hbase
    linarith
  have hlow : ∀ k, T.pts 0 1 ≤ T.pts k 1 := by
    intro k; fin_cases k
    · exact le_rfl
    · exact h10.ge
    · exact hup
  have hseg : segment ℝ (T.pts 0) (T.pts 1) ⊆ frontier R.region := by
    rw [hreg]
    exact base_seg_frontier' (c := T.pts 0 1) T.isCompact.isClosed T.convex
      (carrier_ge T 1 (T.pts 0 1) hlow) (subset_convexHull ℝ _ ⟨0, rfl⟩) (subset_convexHull ℝ _ ⟨1, rfl⟩) rfl h10
  have hvtx := vertex_is_tile_vertex R T hreg
  have ext : ∀ (w : Fin 2) (f : Fin 3 → ℝ), (∀ k, f k = T.pts k w) → ∃ a b : Fin 3, (∀ k, T.pts a w ≤ T.pts k w) ∧ (∀ k, T.pts k w ≤ T.pts b w) := by
    intro w _ _
    obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ (fun k => T.pts k w) ⟨0, Finset.mem_univ _⟩
    obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun k => T.pts k w) ⟨0, Finset.mem_univ _⟩
    exact ⟨a, b, fun k => ha k (Finset.mem_univ _), fun k => hb k (Finset.mem_univ _)⟩
  obtain ⟨ax, bx, hax, hbx⟩ := ext 0 (fun k => T.pts k 0) (fun _ => rfl)
  obtain ⟨ay, by', hay, hby⟩ := ext 1 (fun k => T.pts k 1) (fun _ => rfl)
  have tv : ∀ (w : Fin 2) (a : Fin 3), ∃ i k, (R.tile i).pts k w = T.pts a w := fun w a => by
    obtain ⟨i, k, h⟩ := hvtx a; exact ⟨i, k, by rw [h]⟩
  refine Erdos634.Draft.LaczFormal.T51f2.coords_conv_base R S hS (by rw [hreg]; exact T.convex) hne
    (by simpa using hbase) hseg (hF ax 0) (hF bx 0) (hF ay 1) (hF by' 1)
    (fun i k => carrier_ge T 0 _ hax _ (tile_vertex_mem R T hreg i k))
    (fun i k => carrier_le T 0 _ hbx _ (tile_vertex_mem R T hreg i k))
    (fun i k => carrier_ge T 1 _ hay _ (tile_vertex_mem R T hreg i k))
    (fun i k => carrier_le T 1 _ hby _ (tile_vertex_mem R T hreg i k))
    (tv 0 ax) (tv 0 bx) (tv 1 ay) (tv 1 by') i k v

open Erdos634.Draft.LaczFormal.T51f3 in
/-- Witness: the one-tile dissection of `T0 = (0,0),(1,0),(0,1)`; all hypotheses of `coords_tri` hold. -/
theorem coords_tri_witness (i : Fin 1) (k : Fin 3) (v : Fin 2) :
    ((singleTile T0).tile i).pts k v ∈ cotFieldS (modelAngles T0) := by
  have hpt : ∀ k : Fin 3, ∀ v : Fin 2, T0.pts k v ∈ cotFieldS (modelAngles T0) := by
    intro k v; fin_cases k <;> fin_cases v <;> simp [T0, mkTri_pts, mkPt] <;>
      first | exact (cotFieldS _).zero_mem | exact (cotFieldS _).one_mem
  exact coords_tri (singleTile T0) (modelAngles T0) (fun i k l => tile_side_rel (Tri.Congruent.refl T0) k l) T0 rfl
    (by simp [T0, mkTri_pts, mkPt]) (by simp [T0, mkTri_pts, mkPt]) hpt i k v

end Erdos634.Draft.LaczFormal.T51f4
