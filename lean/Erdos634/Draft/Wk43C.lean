import Erdos634.Draft.Wk43B
import Erdos634.Draft.Wk36D

/-!
# Wk43C: assembling a finite list of lattice cells into one regular congruent dissection (DCG 48 (2012), Theorem 2.1 (viii) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 336, "we obtain a regular tiling": regularity is the sum of the cell contributions);
gluing machinery `unionCongruentRegion` (repo), `Wk36A.regular_union`, `Wk36A.remodel`, `Wk36D.tile_sas`.

`assemble_list`: for a list `l` of cells (`(t, a, b)`) with pairwise disjoint interiors there is a `CongruentRegionDissection N` with the prescribed model `M0`
(angles `pi/6, pi/6, 2 pi/3`, sides `eps/sqrt 3` at the vertex `2`), region the union of the cell carriers, and `RegularPQ`.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.Wk36 Erdos634.Laczkovich9z3 Erdos634.RegionDissection
  Erdos634.TilePlacement Erdos634.Draft.Wk35

namespace Erdos634.Draft.Wk43

/-- the carrier of the cell `c = (t, a, b)`. -/
def cellSet {u w : Plane} {ε : ℝ} (F : Fr u w ε) (V0 : Plane) (c : Bool × ℤ × ℤ) : Set Plane :=
  (cellPoly F V0 c.1 c.2.1 c.2.2).carrier

theorem cellSet_closed {u w : Plane} {ε : ℝ} (F : Fr u w ε) (V0 : Plane) (c : Bool × ℤ × ℤ) : IsClosed (cellSet F V0 c) :=
  carrier_closed _

theorem closed_biUnion_list {u w : Plane} {ε : ℝ} (F : Fr u w ε) (V0 : Plane) (l : List (Bool × ℤ × ℤ)) :
    IsClosed (⋃ c ∈ l, cellSet F V0 c) :=
  (l.finite_toSet).isClosed_biUnion (fun c _ => cellSet_closed F V0 c)

theorem disj_biUnion {u w : Plane} {ε : ℝ} (F : Fr u w ε) (V0 : Plane) (A : Set Plane) (l : List (Bool × ℤ × ℤ))
    (h : ∀ c ∈ l, Disjoint (interior (cellSet F V0 c)) (interior A)) :
    Disjoint (interior (⋃ c ∈ l, cellSet F V0 c)) (interior A) := by
  induction l with
  | nil => simp
  | cons c0 l ih =>
    have e : (⋃ c ∈ c0 :: l, cellSet F V0 c) = cellSet F V0 c0 ∪ ⋃ c ∈ l, cellSet F V0 c := by
      ext x; simp
    rw [e]
    exact interior_union_disj (cellSet_closed F V0 c0) (closed_biUnion_list F V0 l)
      (h c0 (List.mem_cons_self ..)) (ih (fun c hc => h c (List.mem_cons_of_mem _ hc)))

theorem assemble_list {u w : Plane} {ε : ℝ} (F : Fr u w ε) (V0 : Plane) (M0 : Tri)
    (h12 : dist (M0.pts 1) (M0.pts 2) = ε / Real.sqrt 3) (h20 : dist (M0.pts 2) (M0.pts 0) = ε / Real.sqrt 3)
    (a0 : angleAt M0 0 = Real.pi / 6) (a1 : angleAt M0 1 = Real.pi / 6) (a2 : angleAt M0 2 = 2 * Real.pi / 3)
    (l : List (Bool × ℤ × ℤ))
    (hp : l.Pairwise (fun c c' => Disjoint (interior (cellSet F V0 c)) (interior (cellSet F V0 c')))) :
    ∃ (N : ℕ) (C : CongruentRegionDissection N), C.model = M0 ∧ C.region = ⋃ c ∈ l, cellSet F V0 c ∧ RegularPQ C := by
  induction l with
  | nil =>
    refine ⟨0, ⟨⟨∅, fun i => i.elim0, by simp, fun i => i.elim0⟩, M0, fun i => i.elim0⟩, rfl, by simp, ?_⟩
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun X => ?_⟩
    unfold cntR
    simp
  | cons c0 l ih =>
    obtain ⟨hh0, hh1⟩ := List.pairwise_cons.mp hp
    obtain ⟨N, Cl, hmod, hreg, hR⟩ := ih hh1
    obtain ⟨Cc, hCc, hRc, d12, d20, b0, b1, b2⟩ := cellDiss_data F V0 c0.1 c0.2.1 c0.2.2
    have hc := tile_sas (T := M0) (U := Cc.model) (by rw [h12, d12]) (by rw [h20, d20]) (by rw [a2, b2])
    have hRc' := regular_remodel Cc M0 hc.1 hc.2 hRc
    have hd : Disjoint (interior (remodel Cc M0 hc.1).region) (interior Cl.region) := by
      show Disjoint (interior Cc.region) (interior Cl.region)
      rw [hCc, hreg]
      exact (disj_biUnion F V0 (cellSet F V0 c0) l (fun c hc' => (hh0 c hc').symm)).symm
    refine ⟨3 + N, unionCongruentRegion (remodel Cc M0 hc.1) Cl hmod.symm hd, rfl, ?_, ?_⟩
    · show Cc.region ∪ Cl.region = _
      rw [hCc, hreg]
      ext x; simp [cellSet]
    · exact regular_union _ _ hmod.symm hd hRc' hR

end Erdos634.Draft.Wk43

#print axioms Erdos634.Draft.Wk43.assemble_list
