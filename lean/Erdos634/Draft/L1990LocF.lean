import Mathlib
import Erdos634.Draft.L1990LocA
import Erdos634.Draft.L1990NC2D

/-!
# Laczkovich, Combinatorica 10 (1990), Lemma 3 for non-convex P -- leaf LocF: edge data, the printed vertex clauses, finiteness on the line

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 3), Beeson-Zhang.

`EdgeData Z P Q`: the edge fields of `PolyHyp` (nondegenerate edges in the frontier, covering it, meeting only in endpoints).
`VertOK Z x1 V`: the two printed clauses at a vertex `V = (x1, y)` of `P`: (CV) `Z` is convex near `V` ("convex angle"), (VS) every open vertical segment
containing `V` meets the interior of `Z`.
`frontier_line_finite`: under `VertOK` at the edge endpoints on the line, the frontier meets the line `x = x1` in finitely many points.
-/

namespace Erdos634.Laczkovich.L1990Loc

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Laczkovich.L1990NC2

structure EdgeData {ι : Type} (Z : Set Plane) (P Q : ι → Plane) : Prop where
  nd : ∀ i, P i ≠ Q i
  seg_front : ∀ i, segment ℝ (P i) (Q i) ⊆ frontier Z
  front : frontier Z ⊆ ⋃ i, segment ℝ (P i) (Q i)
  meet : ∀ i j z, i ≠ j → z ∈ segment ℝ (P i) (Q i) → z ∈ segment ℝ (P j) (Q j) → z = P i ∨ z = Q i

/-- the printed clauses at a vertex `V` on the line `x = x1`. -/
def VertOK (Z : Set Plane) (x1 : ℝ) (V : Plane) : Prop :=
  V 0 = x1 → (∃ ε : ℝ, 0 < ε ∧ Convex ℝ (Z ∩ Metric.ball V ε)) ∧
    ∀ y1 y2 : ℝ, y1 < V 1 → V 1 < y2 → ∃ t, y1 < t ∧ t < y2 ∧ mkPt x1 t ∈ interior Z

theorem plane_ext {a b : Plane} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i; fin_cases i
  · exact h0
  · exact h1

theorem edge_nonvert {ι : Type} {Z : Set Plane} (hZ : IsClosed Z) {P Q : ι → Plane} (ed : EdgeData Z P Q) {x1 : ℝ}
    (i : ι) (hV : VertOK Z x1 (P i)) {y : ℝ} (hy : mkPt x1 y ∈ segment ℝ (P i) (Q i)) : Q i 0 ≠ P i 0 := by
  intro heq
  obtain ⟨t, _, _, h0, _⟩ := seg_coords hy
  simp only [mkPt_zero] at h0
  have hx : (P i) 0 = x1 := by rw [h0, heq]; ring
  obtain ⟨⟨ε, hε, hc⟩, hVS⟩ := hV hx
  have hne : Q i 1 ≠ P i 1 := by
    intro h1
    exact ed.nd i (plane_ext heq.symm h1.symm)
  subst hx
  exact no_vertical_segment hZ heq hne (ed.seg_front i) hε hc hVS

theorem frontier_line_finite {ι : Type} [Finite ι] {Z : Set Plane} (hZ : IsClosed Z) {P Q : ι → Plane} (ed : EdgeData Z P Q)
    {x1 : ℝ} (hV : ∀ i, VertOK Z x1 (P i)) : {y : ℝ | mkPt x1 y ∈ frontier Z}.Finite := by
  have hsub : {y : ℝ | mkPt x1 y ∈ frontier Z} ⊆ ⋃ i, {y : ℝ | mkPt x1 y ∈ segment ℝ (P i) (Q i)} := by
    intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (ed.front hy)
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  refine Set.Finite.subset (Set.finite_iUnion fun i => ?_) hsub
  by_cases hex : ∃ y, mkPt x1 y ∈ segment ℝ (P i) (Q i)
  · obtain ⟨y0, hy0⟩ := hex
    have hne := edge_nonvert hZ ed i (hV i) hy0
    apply Set.Subsingleton.finite
    intro a ha b hb
    have h1 := seg_graph_fwd hne ha
    have h2 := seg_graph_fwd hne hb
    rw [h1, h2]
  · simp only [not_exists] at hex
    convert Set.finite_empty
    ext y
    simp [hex y]

end Erdos634.Laczkovich.L1990Loc

#print axioms Erdos634.Laczkovich.L1990Loc.frontier_line_finite
