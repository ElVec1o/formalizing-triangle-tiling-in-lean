import Mathlib
import Erdos634.Draft.LaczFormalDM140T51f2
import Erdos634.RegionWitness

/-!
# Laczkovich, Discrete Math. 140 (1995) Thm 5.1, ingredient C2: base segment on the frontier, and the witness for `coords_conv_base`

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Thm 2; DM 140 (1995) Thm 5.1), Beeson-Zhang.

* `base_seg_frontier`: a closed convex region lying in `{y >= 0}` and containing two points of the line `y = 0` has the segment between
  them in its frontier (this supplies `hseg` of `coords_conv_base` for a triangular target standing on the x-axis).
* `coords_witness`: the hypotheses of `coords_conv_base` are satisfiable: the one-tile dissection of the triangle `(0,0),(1,0),(0,1)`,
  `S` = its model angles; all tile-vertex coordinates lie in `cotFieldS S` (conclusion checked through the theorem, with `hS` from
  `tile_side_rel` and the min/max `0, 1` attained).
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection Erdos634.Laczkovich.L1990G Erdos634.Laczkovich.L1990H
  Erdos634.Laczkovich.L1990R Erdos634.Laczkovich.L23W Erdos634.RegionWitness

namespace Erdos634.Draft.LaczFormal.T51f3

theorem base_seg_frontier {K : Set Plane} (hK : IsClosed K) (hc : Convex ℝ K) (hy : ∀ z ∈ K, 0 ≤ z 1)
    {x y : Plane} (hx : x ∈ K) (hy' : y ∈ K) (hx1 : x 1 = 0) (hy1 : y 1 = 0) :
    segment ℝ x y ⊆ frontier K := by
  intro z hz
  have hzK : z ∈ K := hc.segment_subset hx hy' hz
  have hz1 : z 1 = 0 := by
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
    simp [PiLp.add_apply, PiLp.smul_apply, hx1, hy1]
  refine frontier_of_escape hK hzK (fun ε hε => ?_)
  refine ⟨z - (ε / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ), ?_, ?_⟩
  · rw [dist_eq_norm]; simp [norm_smul, abs_of_pos hε]; linarith
  · intro hmem
    have := hy _ hmem
    simp [PiLp.sub_apply, hz1] at this
    linarith

noncomputable def T0 : Tri := mkTri 0 0 1 0 0 1 (by simp [det3])

theorem T0_carrier_y : ∀ z ∈ T0.carrier, 0 ≤ z 1 := by
  intro z hz
  have : T0.carrier ⊆ {z : Plane | 0 ≤ z 1} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨k, rfl⟩
      fin_cases k <;> simp [T0, mkTri_pts, mkPt]
    · exact (convex_halfSpace_ge (f := fun z : Plane => z 1) ⟨fun a b => by simp, fun r a => by simp⟩ 0)
  exact this hz

theorem T0_seg : segment ℝ (mkPt 0 0) (mkPt 1 0) ⊆ frontier (singleTile T0).region := by
  refine base_seg_frontier T0.isCompact.isClosed T0.convex T0_carrier_y ?_ ?_ (by simp [mkPt]) (by simp [mkPt])
  · exact subset_convexHull ℝ _ ⟨0, by simp [T0, mkPt]⟩
  · exact subset_convexHull ℝ _ ⟨1, by simp [T0, mkPt]⟩

/-- **Witness**: every hypothesis of `coords_conv_base` holds for the one-tile dissection of `T0`, and its conclusion is obtained. -/
theorem coords_witness (i : Fin 1) (k : Fin 3) (v : Fin 2) :
    ((singleTile T0).tile i).pts k v ∈ cotFieldS (modelAngles T0) := by
  have hpt : ∀ k : Fin 3, ∀ v : Fin 2, T0.pts k v ∈ Set.Icc (0 : ℝ) 1 := by
    intro k v; fin_cases k <;> fin_cases v <;> simp [T0, mkTri_pts, mkPt]
  refine Erdos634.Draft.LaczFormal.T51f2.coords_conv_base (singleTile T0) (modelAngles T0)
    (fun i k l => tile_side_rel (Tri.Congruent.refl T0) k l) T0.convex
    (x := mkPt 0 0) (y := mkPt 1 0) ?_ (by simp [mkPt]) T0_seg
    (xlo := 0) (xhi := 1) (ylo := 0) (yhi := 1)
    (cotFieldS _).zero_mem (cotFieldS _).one_mem (cotFieldS _).zero_mem (cotFieldS _).one_mem
    (fun i k => (hpt k 0).1) (fun i k => (hpt k 0).2) (fun i k => (hpt k 1).1) (fun i k => (hpt k 1).2)
    ⟨0, 0, by simp [singleTile, T0, mkPt]⟩ ⟨0, 1, by simp [singleTile, T0, mkPt]⟩
    ⟨0, 0, by simp [singleTile, T0, mkPt]⟩ ⟨0, 2, by simp [singleTile, T0, mkPt]⟩ i k v
  intro h
  have := congrArg (fun p : Plane => p 0) h
  simp [mkPt] at this

end Erdos634.Draft.LaczFormal.T51f3
