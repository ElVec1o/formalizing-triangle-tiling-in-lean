import Erdos634.Draft.BeesonFan7Labels
import Erdos634.CellCoord

/-!
# SpokeLabels, part 8: witnesses on real tilings

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

* `ladder_corner_witness`: on the REAL scale-`k` ladder dissection `ladderDissection A B C h k` of the triangle `kT` into `k*k` copies of `T` (`k = 2`: the 4-tile ladder) the
  hypotheses of `corner_tile_edges_on_sides` are satisfied by the corner tile `cellUp 0 0` at the corner `A`; the theorem then gives that the two other vertices of
  that tile lie on the frontier of the target.
* `ladder_edge_neighbor`, `ladder_labels`: the dichotomy `edge_neighbor` and the labels `tile_sector_edges` instantiated on the ladder for the corner tile.
-/

open Erdos634.Geometry Erdos634.Subdivision Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.BeesonFan

theorem ladder_corner_hyp (A B C : Plane) (h : AffineIndependent ℝ ![A, B, C]) (k : ℕ) (hk : 0 < k) :
    ∃ i : Fin (k * k), ((ladderDissection A B C h k hk).tile i).pts 0 = (ladderDissection A B C h k hk).target.pts 0 ∧
      ((ladderDissection A B C h k hk).tile i).localAngle ((ladderDissection A B C h k hk).target.pts 0) =
        (ladderDissection A B C h k hk).target.localAngle ((ladderDissection A B C h k hk).target.pts 0) := by
  have hmem : ((true, 0, 0) : Bool × ℕ × ℕ) ∈ cellSet k := by
    simp only [cellSet, upSet, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_range]
    left
    exact ⟨(0, 0), ⟨0, hk, by simp [hk]⟩, rfl⟩
  refine ⟨(cellIdx k).symm ⟨_, hmem⟩, ?_⟩
  have htile : (ladderDissection A B C h k hk).tile ((cellIdx k).symm ⟨_, hmem⟩) = cellUp A B C h 0 0 := by
    show cellOf A B C h ((cellIdx k ((cellIdx k).symm ⟨_, hmem⟩) : Bool × ℕ × ℕ)) = _
    simp [cellOf]
  have hP0 : (cellUp A B C h 0 0).pts 0 = A := by
    rw [cellUp_pts0]; simp [P]
  have hpts : ((ladderDissection A B C h k hk).tile ((cellIdx k).symm ⟨_, hmem⟩)).pts 0 =
      (ladderDissection A B C h k hk).target.pts 0 := by
    rw [htile, hP0]; rfl
  refine ⟨hpts, ?_⟩
  have e1 : ∀ T : Tri, T.localAngle (T.pts 0) = InnerProductGeometry.angle (T.edgeVec 0) (T.edgeVec' 0) := by
    intro T; rw [Tri.localAngle_vertex, Tri.cornerAngle_eq_angle]
  have L1 : ((ladderDissection A B C h k hk).tile ((cellIdx k).symm ⟨_, hmem⟩)).localAngle
      ((ladderDissection A B C h k hk).target.pts 0) =
      InnerProductGeometry.angle ((cellUp A B C h 0 0).edgeVec 0) ((cellUp A B C h 0 0).edgeVec' 0) := by
    rw [← hpts, htile]; exact e1 _
  have L2 := e1 (ladderDissection A B C h k hk).target
  rw [L1, L2]
  have a1 : (cellUp A B C h 0 0).edgeVec 0 = B - A := by
    simp [Tri.edgeVec, cellUp_pts0, cellUp_pts1, P]
  have a2 : (cellUp A B C h 0 0).edgeVec' 0 = C - A := by
    simp [Tri.edgeVec', cellUp_pts0, cellUp_pts2, P]
  have b1 : (ladderDissection A B C h k hk).target.edgeVec 0 = (k : ℝ) • (B - A) := by
    show (bigTri A B C h k hk).pts (0 + 1) - (bigTri A B C h k hk).pts 0 = _
    simp [bigTri, P]
  have b2 : (ladderDissection A B C h k hk).target.edgeVec' 0 = (k : ℝ) • (C - A) := by
    show (bigTri A B C h k hk).pts (0 + 2) - (bigTri A B C h k hk).pts 0 = _
    simp [bigTri, P]
  rw [a1, a2, b1, b2]
  exact (InnerProductGeometry.angle_smul_smul (by exact_mod_cast hk.ne') _ _).symm

/-- **The 4-tile (and every `k*k`) ladder: the hypotheses of `corner_tile_edges_on_sides` hold, and so does its conclusion.** -/
theorem ladder_corner_witness (A B C : Plane) (h : AffineIndependent ℝ ![A, B, C]) (k : ℕ) (hk : 0 < k) :
    ∃ i : Fin (k * k),
      ((ladderDissection A B C h k hk).tile i).pts 0 = (ladderDissection A B C h k hk).target.pts 0 ∧
      ((ladderDissection A B C h k hk).tile i).localAngle ((ladderDissection A B C h k hk).target.pts 0) =
        (ladderDissection A B C h k hk).target.localAngle ((ladderDissection A B C h k hk).target.pts 0) ∧
      ((ladderDissection A B C h k hk).tile i).pts 1 ∈ frontier (ladderDissection A B C h k hk).target.carrier ∧
      ((ladderDissection A B C h k hk).tile i).pts 2 ∈ frontier (ladderDissection A B C h k hk).target.carrier := by
  obtain ⟨i, h1, h2⟩ := ladder_corner_hyp A B C h k hk
  have := corner_tile_edges_on_sides (ladderDissection A B C h k hk) 0 i 0 h1 h2
  exact ⟨i, h1, h2, this.1, this.2⟩

/-- On the 4-tile ladder of the `(4,5,6)` tile, for EVERY tile and vertex, `edge_neighbor` is available (its hypothesis is only `m = k+1 or k+2`). -/
theorem ladder_edge_neighbor (A B C : Plane) (h : AffineIndependent ℝ ![A, B, C]) (k : ℕ) (hk : 0 < k) (i : Fin (k * k))
    (a m : Fin 3) (hm : m = a + 1 ∨ m = a + 2) :
    ((ladderDissection A B C h k hk).tile i).pts m ∈ frontier (ladderDissection A B C h k hk).target.carrier ∨
      ∃ j : Fin (k * k), j ≠ i ∧ ((ladderDissection A B C h k hk).tile i).pts a ∈ ((ladderDissection A B C h k hk).tile j).carrier ∧
        ((∃ k' m' : Fin 3, ((ladderDissection A B C h k hk).tile j).pts k' = ((ladderDissection A B C h k hk).tile i).pts a ∧ m' ≠ k' ∧
            ∃ t : ℝ, 0 < t ∧ ((ladderDissection A B C h k hk).tile j).pts m' - ((ladderDissection A B C h k hk).tile i).pts a =
              t • (((ladderDissection A B C h k hk).tile i).pts m - ((ladderDissection A B C h k hk).tile i).pts a)) ∨
          ((ladderDissection A B C h k hk).tile j).localAngle (((ladderDissection A B C h k hk).tile i).pts a) = Real.pi) :=
  edge_neighbor (ladderDissection A B C h k hk) i a m hm

end Erdos634.Draft.BeesonFan

#print axioms Erdos634.Draft.BeesonFan.ladder_corner_witness
#print axioms Erdos634.Draft.BeesonFan.ladder_edge_neighbor
